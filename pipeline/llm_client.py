"""Reusable streaming OpenAI-compatible LLM client wrapper with live heartbeat telemetry."""

from __future__ import annotations

import argparse
import json
import os
import re
import time
from pathlib import Path
from typing import Any

from dotenv import load_dotenv
from openai import OpenAI


def load_project_env() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    env_file = repo_root / ".env"
    if env_file.exists():
        load_dotenv(env_file, override=False)
    else:
        load_dotenv(override=False)


def _strip_think_tags(text: str) -> str:
    return re.sub(r"<think>.*?</think>", "", text, flags=re.DOTALL | re.IGNORECASE).strip()


def extract_code_block(text: str, lang: str = "lean") -> str:
    """Extract the largest fenced code block matching `lang` (or any fence if none match),
    gracefully handling truncated responses where the closing triple-backtick was cut off."""
    if not text:
        return ""
    cleaned = _strip_think_tags(text)
    patterns = [
        re.compile(rf"```(?:{re.escape(lang)}4?|{re.escape(lang)})\s*\n(.*?)```", re.DOTALL | re.IGNORECASE),
        re.compile(r"```\w*\s*\n(.*?)```", re.DOTALL),
    ]
    for pat in patterns:
        matches = [m.group(1).strip() for m in pat.finditer(cleaned) if m.group(1).strip()]
        if matches:
            return max(matches, key=len)
    # Truncated response fallback: strip unclosed opening fence
    unclosed = re.search(rf"```(?:{re.escape(lang)}4?|\w*)\s*\n(.*)", cleaned, re.DOTALL | re.IGNORECASE)
    if unclosed:
        return unclosed.group(1).strip()
    return cleaned.strip()


class TokenBudgetExceededError(RuntimeError):
    """Raised when cumulative LLM token usage reaches or exceeds `--max-total-tokens`."""

    def __init__(self, used_tokens: int, budget_tokens: int, progress_label: str = "") -> None:
        self.used_tokens = int(used_tokens)
        self.budget_tokens = int(budget_tokens)
        self.progress_label = progress_label
        loc = f" before `{progress_label}`" if progress_label else ""
        super().__init__(
            f"Token budget exceeded{loc}: used {self.used_tokens} >= limit {self.budget_tokens}"
        )


def _repair_invalid_json_escapes(text: str) -> str:
    """Double unescaped backslashes inside JSON string literals when they do not form a valid
    JSON escape (e.g. raw LaTeX `\\emph`, `\\sum`, `\\vec`, `\\{`, `\\underline`)."""
    out: list[str] = []
    in_str = False
    i = 0
    n = len(text)
    valid_simple = {'"', "\\", "/", "b", "f", "n", "r", "t"}
    hex_chars = set("0123456789abcdefABCDEF")
    while i < n:
        ch = text[i]
        if not in_str:
            out.append(ch)
            if ch == '"':
                in_str = True
            i += 1
        else:
            if ch == '"':
                out.append(ch)
                in_str = False
                i += 1
            elif ch == "\\":
                if i + 1 < n:
                    nxt = text[i + 1]
                    if nxt in valid_simple:
                        out.append("\\")
                        out.append(nxt)
                        i += 2
                    elif (
                        nxt == "u"
                        and i + 5 < n
                        and all(c in hex_chars for c in text[i + 2 : i + 6])
                    ):
                        out.append(text[i : i + 6])
                        i += 6
                    else:
                        out.append("\\\\")
                        i += 1
                else:
                    out.append("\\\\")
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def extract_json_block(text: str) -> Any:
    """Extract and parse a JSON object or array from an LLM response, auto-repairing
    unescaped LaTeX backslashes inside string literals if strict parsing fails."""
    if not text:
        raise ValueError("Empty LLM response when expecting JSON")
    cleaned = _strip_think_tags(text)
    fenced = re.findall(r"```(?:json)?\s*\n(.*?)```", cleaned, re.DOTALL | re.IGNORECASE)
    candidates = [c.strip() for c in fenced if c.strip()]
    candidates.append(cleaned.strip())

    for open_ch, close_ch in [("{", "}"), ("[", "]")]:
        start = cleaned.find(open_ch)
        end = cleaned.rfind(close_ch)
        if start != -1 and end > start:
            candidates.append(cleaned[start : end + 1].strip())

    last_err: Exception | None = None
    for cand in candidates:
        try:
            return json.loads(cand)
        except Exception as exc:
            last_err = exc
            try:
                repaired = _repair_invalid_json_escapes(cand)
                if repaired != cand:
                    return json.loads(repaired)
            except Exception as exc2:
                last_err = exc2
    raise ValueError(f"Could not parse JSON from LLM output: {last_err}")


class LLMClient:
    """OpenAI-compatible streaming chat client with adaptive token/reasoning retry."""

    def __init__(
        self,
        api_key: str | None = None,
        base_url: str | None = None,
        model: str | None = None,
        reasoning_effort: str | None = None,
        timeout: float = 120.0,
        max_retries: int = 5,
        max_total_tokens: int | None = None,
    ) -> None:
        load_project_env()
        env_llm_key = os.environ.get("LLM_API_KEY", "").strip()
        env_openai_key = os.environ.get("OPENAI_API_KEY", "").strip()
        env_minimax_key = os.environ.get("MINIMAX_API_KEY", "").strip()
        using_minimax_fallback = not (api_key or env_llm_key or env_openai_key) and bool(env_minimax_key)

        self.api_key = (api_key or env_llm_key or env_openai_key or env_minimax_key).strip()
        default_base_url = (
            "https://api.minimaxi.com/v1" if using_minimax_fallback else "https://api.openai.com/v1"
        )
        self.base_url = (
            base_url
            or os.environ.get("LLM_BASE_URL", "").strip()
            or os.environ.get("OPENAI_BASE_URL", "").strip()
            or os.environ.get("MINIMAX_BASE_URL", "").strip()
            or default_base_url
        ).strip()
        default_model = "MiniMax-M4" if using_minimax_fallback else "gpt-4o"
        self.model = (
            model
            or os.environ.get("LLM_MODEL", "").strip()
            or os.environ.get("OPENAI_MODEL", "").strip()
            or os.environ.get("MINIMAX_MODEL", "").strip()
            or default_model
        ).strip()
        self.reasoning_effort = (
            reasoning_effort
            if reasoning_effort is not None
            else (
                os.environ.get("LLM_REASONING_EFFORT", "").strip()
                or os.environ.get("OPENAI_REASONING_EFFORT", "").strip()
                or os.environ.get("MINIMAX_REASONING_EFFORT", "").strip()
            )
        )
        self.max_retries = max_retries
        self.max_total_tokens: int | None = (
            int(max_total_tokens) if max_total_tokens and int(max_total_tokens) > 0 else None
        )
        self.calls = 0
        self.total_prompt_tokens = 0
        self.total_completion_tokens = 0
        self.total_reasoning_tokens = 0
        if not self.api_key:
            raise RuntimeError(
                "LLM_API_KEY (or OPENAI_API_KEY / MINIMAX_API_KEY) is not set. "
                "Copy .env.example to .env and configure your OpenAI-compatible provider."
            )
        self.client = OpenAI(
            api_key=self.api_key,
            base_url=self.base_url,
            timeout=timeout,
        )

    def usage_summary(self) -> dict[str, int]:
        return {
            "calls": self.calls,
            "prompt_tokens": self.total_prompt_tokens,
            "completion_tokens": self.total_completion_tokens,
            "reasoning_tokens": self.total_reasoning_tokens,
            "total_tokens": self.total_prompt_tokens + self.total_completion_tokens,
        }

    def restore_usage(self, usage: dict[str, Any] | None) -> None:
        if not usage:
            return
        self.calls = int(usage.get("calls") or 0)
        self.total_prompt_tokens = int(usage.get("prompt_tokens") or 0)
        self.total_completion_tokens = int(usage.get("completion_tokens") or 0)
        self.total_reasoning_tokens = int(usage.get("reasoning_tokens") or 0)

    def chat(
        self,
        messages: list[dict[str, str]],
        *,
        model: str | None = None,
        temperature: float | None = None,
        max_tokens: int | None = None,
        reasoning_effort: str | None = None,
        stream: bool = True,
        progress_label: str = "",
        heartbeat_sec: float = 20.0,
        bypass_budget: bool = False,
        auto_escalate_on_truncation: bool = True,
    ) -> dict[str, Any]:
        used_tokens = self.total_prompt_tokens + self.total_completion_tokens
        if (
            not bypass_budget
            and self.max_total_tokens is not None
            and used_tokens >= self.max_total_tokens
        ):
            raise TokenBudgetExceededError(used_tokens, self.max_total_tokens, progress_label)
        kwargs: dict[str, Any] = {
            "model": model or self.model,
            "messages": messages,
        }
        if temperature is not None:
            kwargs["temperature"] = temperature
        if max_tokens is not None:
            kwargs["max_tokens"] = max_tokens
        effort = self.reasoning_effort if reasoning_effort is None else reasoning_effort
        if effort:
            kwargs["reasoning_effort"] = effort

        last_exc: Exception | None = None
        for attempt in range(1, self.max_retries + 1):
            t0 = time.monotonic()
            last_beat = t0
            try:
                if stream:
                    stream_resp = self.client.chat.completions.create(
                        **kwargs,
                        stream=True,
                        stream_options={"include_usage": True},
                    )
                    content_parts: list[str] = []
                    reasoning_parts: list[str] = []
                    content_chars = 0
                    reasoning_chars = 0
                    finish_reason: str | None = None
                    usage: dict[str, Any] | None = None
                    resp_model = kwargs["model"]
                    for chunk in stream_resp:
                        if getattr(chunk, "model", None):
                            resp_model = chunk.model
                        if getattr(chunk, "usage", None):
                            usage = chunk.usage.model_dump()
                        if chunk.choices:
                            ch = chunk.choices[0]
                            if ch.finish_reason:
                                finish_reason = ch.finish_reason
                            delta = ch.delta
                            if getattr(delta, "content", None):
                                content_parts.append(delta.content)
                                content_chars += len(delta.content)
                            if getattr(delta, "reasoning_content", None):
                                reasoning_parts.append(delta.reasoning_content)
                                reasoning_chars += len(delta.reasoning_content)
                        now = time.monotonic()
                        if progress_label and heartbeat_sec > 0 and (now - last_beat) >= heartbeat_sec:
                            print(
                                f"        ... [{progress_label}] {now - t0:.0f}s | "
                                f"reasoning={reasoning_chars}c | output={content_chars}c",
                                flush=True,
                            )
                            last_beat = now
                    content = "".join(content_parts)
                    reasoning = "".join(reasoning_parts) or None
                else:
                    resp = self.client.chat.completions.create(**kwargs)
                    choice = resp.choices[0]
                    msg = choice.message
                    resp_model = resp.model
                    finish_reason = getattr(choice, "finish_reason", None)
                    reasoning = getattr(msg, "reasoning_content", None)
                    content = msg.content or ""
                    usage = resp.usage.model_dump() if resp.usage else None

                elapsed = round(time.monotonic() - t0, 2)
                self.calls += 1
                call_tokens = 0
                if usage:
                    pt = int(usage.get("prompt_tokens") or 0)
                    ct = int(usage.get("completion_tokens") or 0)
                    details = usage.get("completion_tokens_details") or {}
                    rt = int(details.get("reasoning_tokens") or 0) if isinstance(details, dict) else 0
                    self.total_prompt_tokens += pt
                    self.total_completion_tokens += ct
                    self.total_reasoning_tokens += rt
                    call_tokens = pt + ct

                if auto_escalate_on_truncation and not content.strip() and finish_reason == "length" and attempt < self.max_retries:
                    cur_mt = int(kwargs.get("max_tokens") or 16384)
                    next_mt = min(cur_mt * 2, 65536)
                    if next_mt > cur_mt:
                        kwargs["max_tokens"] = next_mt
                        if progress_label:
                            print(
                                f"        ... [{progress_label}] truncated at max_tokens={cur_mt}; retrying with {next_mt}",
                                flush=True,
                            )
                        continue
                    # Already at 65536 cap: step down reasoning_effort & nudge conciseness instead of repeating an identical call
                    cur_eff = kwargs.get("reasoning_effort") or "medium"
                    step_down = {"high": "medium", "medium": "low"}.get(cur_eff)
                    if step_down is not None:
                        kwargs["reasoning_effort"] = step_down
                        nudged = list(kwargs.get("messages") or [])
                        nudged.append(
                            {
                                "role": "user",
                                "content": "Your previous attempt hit the 65536-token ceiling during internal reasoning. Keep internal thought very brief (<400 words) and output the final Lean code or JSON block directly.",
                            }
                        )
                        kwargs["messages"] = nudged
                        if progress_label:
                            print(
                                f"        ... [{progress_label}] truncated at cap {cur_mt}; stepping reasoning_effort {cur_eff}->{step_down} with conciseness nudge",
                                flush=True,
                            )
                        continue

                if progress_label:
                    print(
                        f"        [{progress_label}] done in {elapsed:.1f}s | tokens={call_tokens} | finish={finish_reason}",
                        flush=True,
                    )
                return {
                    "model": resp_model,
                    "content": content,
                    "reasoning_content": reasoning,
                    "finish_reason": finish_reason,
                    "usage": usage,
                    "call_tokens": call_tokens,
                    "elapsed_sec": elapsed,
                }
            except Exception as exc:
                last_exc = exc
                if attempt < self.max_retries:
                    time.sleep(min(2.0 * attempt, 8.0))
        raise RuntimeError(f"LLM API call failed after {self.max_retries} attempts: {last_exc}")


# Backwards-compatible alias
MiniMaxClient = LLMClient


def main() -> None:
    parser = argparse.ArgumentParser(description="Smoke-test OpenAI-compatible LLM client.")
    parser.add_argument(
        "--prompt",
        default="Reply with exactly one Lean 4 one-liner theorem proving 1 + 1 = 2.",
    )
    parser.add_argument("--base-url", default=None)
    parser.add_argument("--model", default=None)
    parser.add_argument("--reasoning-effort", default=None)
    args = parser.parse_args()

    client = LLMClient(
        base_url=args.base_url,
        model=args.model,
        reasoning_effort=args.reasoning_effort,
    )
    result = client.chat(
        [
            {"role": "system", "content": "You are a concise Lean 4 assistant."},
            {"role": "user", "content": args.prompt},
        ],
        max_tokens=512,
        progress_label="smoke",
    )
    print(f"Endpoint: {client.base_url}")
    print(f"Model:    {result['model']}")
    print(f"Usage:    {result['usage']}")
    print("--- Response ---")
    print(result["content"])


if __name__ == "__main__":
    main()
