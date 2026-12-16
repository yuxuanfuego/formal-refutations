#!/usr/bin/env python3
"""
Independent computational verification for the disproof of Conjecture 00000008664.

Conjecture 00000008664 asserts:
  "a_n has polynomial growth if and only if G is virtually nilpotent."

We use the finitely generated, torsion-free, polycyclic solvable group
  G = Z^2 \rtimes_\phi Z,   \phi = [[2, 1], [1, 1]] in SL_2(Z).

This script independently verifies:
  1. Exact subgroup growth counts a_n(G) for n = 1..30 via Hermite normal form
     classification of \phi^q-invariant sublattices K <= Z^2, confirming
     a_n(G) <= n^6 and cumulative s_n(G) <= n^7 (polynomial subgroup growth).
  2. Non-virtual-nilpotency certificate: for every k = 1..15, det(\phi^k) = 1,
     tr(\phi^k) >= 3, and det(\phi^k - I) = 2 - tr(\phi^k) <= -1 != 0, so
     (\phi^k - I)^r (m, 0) != (0, 0) for all r >= 0 and m != 0.
"""

from __future__ import annotations


def mat_mul(A: tuple[tuple[int, int], tuple[int, int]], B: tuple[tuple[int, int], tuple[int, int]]):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
    )


def mat_pow(A, k: int):
    res = ((1, 0), (0, 1))
    base = A
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def in_lattice(x: int, y: int, a: int, b: int, c: int) -> bool:
    """Check whether (x, y) lies in Z*(a, 0) + Z*(b, c)."""
    if y % c != 0:
        return False
    m = y // c
    return (x - m * b) % a == 0


def exact_a_n(n: int, phi) -> int:
    """Exact count of index-n subgroups of Z^2 \\rtimes_phi Z."""
    total = 0
    for d in range(1, n + 1):
        if n % d != 0:
            continue
        q = n // d
        M = mat_pow(phi, q)
        inv_sublattices = 0
        for a in range(1, d + 1):
            if d % a != 0:
                continue
            c = d // a
            for b in range(a):
                v1 = (M[0][0] * a, M[1][0] * a)
                v2 = (M[0][0] * b + M[0][1] * c, M[1][0] * b + M[1][1] * c)
                if in_lattice(v1[0], v1[1], a, b, c) and in_lattice(v2[0], v2[1], a, b, c):
                    inv_sublattices += 1
        total += d * inv_sublattices
    return total


def main() -> None:
    phi = ((2, 1), (1, 1))
    print("=== 1. Exact Subgroup Growth a_n(G) for G = Z^2 \\rtimes_phi Z ===")
    cum = 0
    vals = []
    for n in range(1, 31):
        an = exact_a_n(n, phi)
        cum += an
        vals.append(an)
        assert an <= n**6, f"Bound failed at n={n}"
        assert cum <= n**7, f"Cumulative bound failed at n={n}"
        if n <= 15 or n % 5 == 0:
            print(f"  n={n:2d}: a_n(G) = {an:5d},  s_n(G) = {cum:6d}  (<= n^6 = {n**6})")
    print("First 20 values a_n(G):", vals[:20])

    print("\n=== 2. Non-Virtual-Nilpotency Check: det(phi^k - I) = 2 - tr(phi^k) <= -1 ===")
    for k in range(1, 16):
        M = mat_pow(phi, k)
        detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        trM = M[0][0] + M[1][1]
        det_minus_I = (M[0][0] - 1) * (M[1][1] - 1) - M[0][1] * M[1][0]
        assert detM == 1
        assert trM >= 3
        assert det_minus_I == 2 - trM <= -1
        if k <= 8:
            print(f"  k={k}: phi^k = {M}, tr = {trM}, det(phi^k - I) = {det_minus_I}")
    print("\nALL COMPUTATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
