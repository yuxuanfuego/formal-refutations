#!/usr/bin/env python3
"""Independent exact-rational verification for Proof of Conjecture 00000009494 (Schwartz-Zippel)."""

from fractions import Fraction
import itertools


def check_poly(name, n, deg, S, eval_fn, mod=None):
    total = len(S) ** n
    zeros = 0
    for pt in itertools.product(S, repeat=n):
        val = eval_fn(pt)
        if mod is not None:
            val %= mod
        if val == 0:
            zeros += 1
    nonzeros = total - zeros
    p_zero = Fraction(zeros, total)
    p_nz = Fraction(nonzeros, total)
    upper = Fraction(deg, len(S))
    lower = 1 - upper
    assert p_zero + p_nz == 1
    assert p_zero <= upper, f"{name}: zero prob {p_zero} > {upper}"
    assert p_nz >= lower, f"{name}: nonvanishing prob {p_nz} < {lower}"
    print(
        f"  {name:34s} | n={n}, d={deg}, |S|={len(S):2d} | "
        f"P[p!=0]={str(p_nz):7s} >= 1-d/|S|={str(lower):7s}"
    )
    return p_zero, p_nz


def main():
    print("=== 1. Exact Schwartz-Zippel Nonvanishing Probability Checks ===")
    S7 = list(range(7))
    S5 = list(range(5))
    check_poly("x0*x1 - x2 (Z, S={0..6})", 3, 2, S7, lambda x: x[0] * x[1] - x[2])
    check_poly("x0^2 + x1^2 - 1 (F_7)", 2, 2, S7, lambda x: x[0] ** 2 + x[1] ** 2 - 1, mod=7)
    check_poly("x0*x1*x2 + x0 - x1 (F_5)", 3, 3, S5, lambda x: x[0] * x[1] * x[2] + x[0] - x[1], mod=5)
    check_poly("det 2x2: x0*x3 - x1*x2 (F_5)", 4, 2, S5, lambda x: x[0] * x[3] - x[1] * x[2], mod=5)
    check_poly("x0^3 - x1*x2 + 2 (F_7)", 3, 3, S7, lambda x: x[0] ** 3 - x[1] * x[2] + 2, mod=7)

    print("\n=== 2. Exact Tightness Witness p_T(x) = prod_{t in T} (x_0 - t) ===")
    for n in (1, 2, 3):
        S = list(range(6))
        for d in range(len(S) + 1):
            T = S[:d]

            def eval_t(x, T=T):
                prod = 1
                for t in T:
                    prod *= (x[0] - t)
                return prod

            p_zero, p_nz = check_poly(f"tightnessPoly(n={n}, d={d})", n, d, S, eval_t)
            assert p_zero == Fraction(d, len(S))
            assert p_nz == 1 - Fraction(d, len(S))

    print("\nALL COMPUTATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
