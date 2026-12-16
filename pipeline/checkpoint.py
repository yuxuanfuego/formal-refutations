"""Atomic JSON checkpoint & resume manager for staged Lean 4 paper verification."""

from __future__ import annotations

import datetime as dt
import json
import os
from pathlib import Path
from typing import Any


class CheckpointManager:
    """Manages persistent stage- and item-level state in `.source/checkpoint.json`."""

    VERSION = "0.2"

    def __init__(self, path: Path) -> None:
        self.path = path
        self.data: dict[str, Any] = {}

    def exists(self) -> bool:
        return self.path.exists()

    def init_new(
        self,
        *,
        paper_id: str,
        mode: str,
        model: str,
        lib_name: str,
        source_meta: dict[str, Any],
    ) -> dict[str, Any]:
        now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.data = {
            "version": self.VERSION,
            "paper_id": paper_id,
            "mode": mode,
            "model": model,
            "lib_name": lib_name,
            "stage": "ingested",
            "created_at_utc": now,
            "updated_at_utc": now,
            "source": source_meta,
            "plan": None,
            "mathlib_context": "",
            "skeleton_code": "",
            "skeleton_iters": 0,
            "skeleton_alignment": None,
            "current_code": "",
            "items": [],
            "usage": {
                "calls": 0,
                "prompt_tokens": 0,
                "completion_tokens": 0,
                "reasoning_tokens": 0,
                "total_tokens": 0,
            },
        }
        self.save()
        return self.data

    def load(self) -> dict[str, Any]:
        self.data = json.loads(self.path.read_text(encoding="utf-8"))
        return self.data

    def save(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.data["updated_at_utc"] = dt.datetime.now(dt.timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%SZ"
        )
        tmp = self.path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(self.data, indent=2, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, self.path)

    def set_stage(self, stage: str, *, usage: dict[str, int] | None = None) -> None:
        self.data["stage"] = stage
        if usage is not None:
            self.data["usage"] = dict(usage)
        self.save()

    def init_items(self, slots_info: list[dict[str, Any]]) -> None:
        existing_by_id = {it["id"]: it for it in (self.data.get("items") or [])}
        merged: list[dict[str, Any]] = []
        for s in slots_info:
            iid = s["id"]
            if iid in existing_by_id and existing_by_id[iid].get("status") == "proved":
                merged.append(existing_by_id[iid])
            else:
                merged.append(
                    {
                        "id": iid,
                        "decl_name": s.get("decl_name", ""),
                        "signature_norm": s.get("signature_norm", ""),
                        "status": "proved" if not s.get("has_sorry", True) else "pending",
                        "attempts": 0,
                        "duration_sec": 0.0,
                        "tokens": 0,
                        "last_error": None,
                    }
                )
        self.data["items"] = merged
        self.save()

    def update_item(
        self,
        item_id: str,
        *,
        status: str,
        attempts: int,
        duration_sec: float,
        tokens: int,
        last_error: str | None = None,
        current_code: str | None = None,
        usage: dict[str, int] | None = None,
        decomposed: bool | None = None,
    ) -> None:
        for it in self.data.get("items") or []:
            if it["id"] == item_id:
                it["status"] = status
                it["attempts"] = attempts
                it["duration_sec"] = round(duration_sec, 2)
                it["tokens"] = tokens
                it["last_error"] = last_error
                if decomposed is not None:
                    it["decomposed"] = decomposed
                break
        if current_code is not None:
            self.data["current_code"] = current_code
        if usage is not None:
            self.data["usage"] = dict(usage)
        self.save()

    def pending_items(self) -> list[dict[str, Any]]:
        return [
            it for it in (self.data.get("items") or []) if it.get("status") != "proved"
        ]

    def summary_counts(self) -> dict[str, int]:
        items = self.data.get("items") or []
        return {
            "total": len(items),
            "proved": sum(1 for it in items if it.get("status") == "proved"),
            "failed": sum(1 for it in items if it.get("status") == "failed"),
            "pending": sum(1 for it in items if it.get("status") == "pending"),
        }
