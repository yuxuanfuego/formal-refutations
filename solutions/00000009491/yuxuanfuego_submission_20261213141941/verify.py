#!/usr/bin/env python3
"""Independent exact computational verification for Conjecture 00000009491
(Alon's Combinatorial Nullstellensatz: Ideal Form, Nonvanishing Degree Criterion,
and Grid-Cover Degree Lower Bound & Sharpness).
"""
from __future__ import annotations

from collections import defaultdict
from itertools import product
from typing import Dict, List, Optional, Tuple

Monomial = Tuple[int, ...]
Poly = Dict[Monomial, int]


def norm(p: Poly, mod: Optional[int] = None) -> Poly:
    out: Poly = {}
    for m, c in p.items():
        if mod is not None:
            c %= mod
        if c != 0:
            out[m] = c
    return out


def add_p(a: Poly, b: Poly, mod: Optional[int] = None) -> Poly:
    res = defaultdict(int, a)
    for m, c in b.items():
        res[m] += c
    return norm(res, mod)


def sub_p(a: Poly, b: Poly, mod: Optional[int] = None) -> Poly:
    res = defaultdict(int, a)
    for m, c in b.items():
        res[m] -= c
    return norm(res, mod)


def mul_p(a: Poly, b: Poly, mod: Optional[int] = None) -> Poly:
    res: Dict[Monomial, int] = defaultdict(int)
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            res[m] += c1 * c2
    return norm(res, mod)


def const_p(n: int, c: int, mod: Optional[int] = None) -> Poly:
    return norm({(0,) * n: c}, mod)


def var_p(n: int, i: int) -> Poly:
    m = [0] * n
    m[i] = 1
    return {tuple(m): 1}


def grid_poly(n: int, i: int, Si: List[int], mod: Optional[int] = None) -> Poly:
    res = const_p(n, 1, mod)
    xi = var_p(n, i)
    for s in Si:
        res = mul_p(res, sub_p(xi, const_p(n, s, mod), mod), mod)
    return res


def total_degree(p: Poly) -> int:
    if not p:
        return 0
    return max(sum(m) for m in p)


def eval_p(p: Poly, pt: Tuple[int, ...], mod: Optional[int] = None) -> int:
    tot = 0
    for m, c in p.items():
        term = c
        for x, e in zip(pt, m):
            if e:
                term *= pow(x, e, mod) if mod is not None else (x ** e)
                if mod is not None:
                    term %= mod
        tot += term
    return tot % mod if mod is not None else tot


def poly_div_by_grid(
    f: Poly, S: List[List[int]], mod: Optional[int] = None
) -> Tuple[List[Poly], Poly]:
    """Constructive coordinatewise monic reduction matching the Lean 4 proof of Theorem 1.1:
    f = sum_i h_i * g_i + r with deg_{X_i}(r) < |S_i| and deg(h_i) + |S_i| <= deg(f).
    """
    n = len(S)
    hs: List[Poly] = [{} for _ in range(n)]
    r = dict(f)
    for i in range(n):
        gi = grid_poly(n, i, S[i], mod)
        di = len(S[i])
        while True:
            # Find highest degree in X_i among monomials with deg_{X_i} >= di
            candidates = [m for m in r if m[i] >= di]
            if not candidates:
                break
            max_xi = max(m[i] for m in candidates)
            step: Poly = {}
            for m, c in list(r.items()):
                if m[i] == max_xi:
                    shifted = list(m)
                    shifted[i] -= di
                    step[tuple(shifted)] = c
            hs[i] = add_p(hs[i], step, mod)
            r = sub_p(r, mul_p(step, gi, mod), mod)
    return hs, r


def main() -> None:
    print("=== 1. Alon Theorem 1.1 (Constructive Ideal / Grid-Cover Representation) ===")
    ideal_cases = [
        (
            "f vanishes on {0,1} x {0,1,2} (Z)",
            [[0, 1], [0, 1, 2]],
            None,
            lambda n, S, mod: add_p(
                mul_p(add_p(var_p(n, 0), var_p(n, 1), mod), grid_poly(n, 0, S[0], mod), mod),
                mul_p(const_p(n, 3, mod), grid_poly(n, 1, S[1], mod), mod),
                mod,
            ),
        ),
        (
            "f vanishes on {1,2,4} x {0,3} x {1,4} (F_7)",
            [[1, 2, 4], [0, 3], [1, 4]],
            7,
            lambda n, S, mod: add_p(
                add_p(
                    mul_p(var_p(n, 2), grid_poly(n, 0, S[0], mod), mod),
                    mul_p(mul_p(var_p(n, 0), var_p(n, 1), mod), grid_poly(n, 1, S[1], mod), mod),
                    mod,
                ),
                mul_p(add_p(var_p(n, 0), const_p(n, 5, mod), mod), grid_poly(n, 2, S[2], mod), mod),
                mod,
            ),
        ),
        (
            "x0^3 - x0 vanishes on {-1,0,1} x {0,2} (Z)",
            [[-1, 0, 1], [0, 2]],
            None,
            lambda n, S, mod: sub_p(
                mul_p(mul_p(var_p(n, 0), var_p(n, 0), mod), var_p(n, 0), mod),
                var_p(n, 0),
                mod,
            ),
        ),
    ]
    for name, S, mod, builder in ideal_cases:
        n = len(S)
        f = builder(n, S, mod)
        for pt in product(*S):
            assert eval_p(f, pt, mod) == 0, f"f failed to vanish at {pt}"
        hs, rem = poly_div_by_grid(f, S, mod)
        assert rem == {}, f"Nonzero remainder for {name}: {rem}"
        reconstructed: Poly = {}
        for i in range(n):
            reconstructed = add_p(reconstructed, mul_p(hs[i], grid_poly(n, i, S[i], mod), mod), mod)
            if hs[i]:
                assert total_degree(hs[i]) + len(S[i]) <= total_degree(f), (
                    f"Degree bound failed for {name}, coord {i}"
                )
        assert reconstructed == f, f"Reconstruction mismatch for {name}"
        degs = [total_degree(h) if h else None for h in hs]
        print(f"  {name:44s} | deg(f)={total_degree(f)} | h_degs={degs} | rem=0 OK")

    print("\n=== 2. Alon Theorem 1.2 (Degree Criterion for Nonvanishing) ===")
    nonvanishing_cases = [
        (
            "x0^2*x1 - x0*x1^2 + 3*x0 + 1 (Z)",
            {(2, 1): 1, (1, 2): -1, (1, 0): 3, (0, 0): 1},
            (2, 1),
            [[0, 1, 2], [-1, 1]],
            None,
        ),
        (
            "Vandermonde prod_{i<j}(x_j - x_i), n=3 (F_5)",
            {(0, 1, 2): 1, (0, 2, 1): 4, (1, 0, 2): 4, (1, 2, 0): 1, (2, 0, 1): 1, (2, 1, 0): 4},
            (0, 1, 2),
            [[0], [0, 1], [0, 1, 2]],
            5,
        ),
        (
            "x0^2*x1*x2 + 2*x0^3 - x1^2*x2^2 (F_7)",
            {(2, 1, 1): 1, (3, 0, 0): 2, (0, 2, 2): 6},
            (2, 1, 1),
            [[1, 3, 5], [0, 4], [2, 6]],
            7,
        ),
        (
            "(x0 + x1)^3 = x0^3 + 3x0^2x1 + 3x0x1^2 + x1^3 (F_5)",
            {(3, 0): 1, (2, 1): 3, (1, 2): 3, (0, 3): 1},
            (2, 1),
            [[0, 1, 2], [0, 1]],
            5,
        ),
    ]
    for name, f, t, S, mod in nonvanishing_cases:
        f = norm(f, mod)
        assert total_degree(f) == sum(t)
        assert f.get(t, 0) != 0
        assert all(ti < len(Si) for ti, Si in zip(t, S))
        witness = None
        for pt in product(*S):
            val = eval_p(f, pt, mod)
            if val != 0:
                witness = (pt, val)
                break
        assert witness is not None, f"No nonvanishing witness for {name}!"
        print(
            f"  {name:52s} | t={t}, |S|={[len(s) for s in S]} | witness={witness[0]}, f={witness[1]}"
        )

    print("\n=== 3. Grid-Cover Degree Lower Bound & Exact Sharpness Witness ===")
    grid_cases = [
        ("Z grid {0,1,2} x {0,1}", [[0, 1, 2], [0, 1]], (2, 1), None),
        ("F_5 grid {0,1,2} x {1,3,4}", [[0, 1, 2], [1, 3, 4]], (1, 3), 5),
        ("F_7 grid {0,2} x {1,4,6} x {3,5}", [[0, 2], [1, 4, 6], [3, 5]], (0, 6, 5), 7),
    ]
    for name, S, a_star, mod in grid_cases:
        n = len(S)
        expected_deg = sum(len(Si) - 1 for Si in S)
        # Canonical sharpness polynomial q = prod_i prod_{s in S_i \ {a*_i}} (X_i - s)
        q = const_p(n, 1, mod)
        for i in range(n):
            Ti = [s for s in S[i] if s != a_star[i]]
            q = mul_p(q, grid_poly(n, i, Ti, mod), mod)
        assert total_degree(q) == expected_deg
        val_star = eval_p(q, a_star, mod)
        assert val_star != 0
        for pt in product(*S):
            if pt != a_star:
                assert eval_p(q, pt, mod) == 0
        # Exhaustive linear-algebra check over F_p (or small Z grid): no poly of degree < expected_deg
        # vanishes on (prod S_i) \ {a*} while being nonzero at a*
        if mod is not None:
            # Verify via exact Gaussian elimination over F_p on all monomials of degree < expected_deg
            monoms = [
                m
                for m in product(*(range(expected_deg) for _ in range(n)))
                if sum(m) < expected_deg
            ]
            other_pts = [pt for pt in product(*S) if pt != a_star]
            # Build matrix rows for other_pts + target row for a_star; show a_star row is in row-span of other_pts
            def eval_row(pt: Tuple[int, ...]) -> List[int]:
                row = []
                for m in monoms:
                    v = 1
                    for x, e in zip(pt, m):
                        v = (v * pow(x, e, mod)) % mod
                    row.append(v)
                return row

            basis: List[Tuple[int, List[int]]] = []
            for pt in other_pts:
                vec = eval_row(pt)
                for piv, bvec in basis:
                    if vec[piv] != 0:
                        factor = vec[piv]
                        vec = [(a - factor * b) % mod for a, b in zip(vec, bvec)]
                for idx, val in enumerate(vec):
                    if val != 0:
                        inv = pow(val, mod - 2, mod)
                        vec = [(x * inv) % mod for x in vec]
                        basis.append((idx, vec))
                        break
            target = eval_row(a_star)
            for piv, bvec in basis:
                if target[piv] != 0:
                    factor = target[piv]
                    target = [(a - factor * b) % mod for a, b in zip(target, bvec)]
            assert all(x == 0 for x in target), (
                f"Unexpected poly of degree < {expected_deg} separating {a_star}!"
            )
            extra = f" | no separator of deg < {expected_deg} (exact F_{mod} rank check)"
        else:
            extra = ""
        print(
            f"  {name:34s} | deg(q)={total_degree(q)} == sum(|S_i|-1)={expected_deg} | q(a*)={val_star}{extra}"
        )

    print("\nALL COMPUTATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
