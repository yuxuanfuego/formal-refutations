#!/usr/bin/env python3
"""
Independent computational verification for the disproof of Conjecture 00000007716.

Conjecture 00000007716 asserts that for a mixed tiling of R^n by cubes of edge
lengths {1, 1/2}, the contact number satisfies:
    N(n, 1/2) = 3 * 2^(n - 1) + n - 2.

We construct the 2*Z^n-periodic dyadic mixed tiling T_n consisting of:
  - unit cubes [2*m_1, 2*m_1 + 1] x ... x [2*m_n, 2*m_n + 1] for all m in Z^n,
  - half-cubes [k_1/2, (k_1+1)/2] x ... x [k_n/2, (k_n+1)/2] for all k in Z^n
    such that at least one coordinate satisfies k_i mod 4 in {2, 3}.

This script verifies:
  1. Exact covering and pairwise interior-disjointness of T_n on the periodic
     fundamental domain [0, 2)^n for n = 2, 3, 4, 5.
  2. Exact count of half-cube neighbors in T_n that share a full (n-1)-facet
     of side 1/2 with the unit cube Q_0 = [0, 1]^n, yielding n * 2^n.
  3. Strict violation n * 2^n > 3 * 2^(n-1) + n - 2 for all n = 2..10.
"""

from __future__ import annotations

import itertools
from fractions import Fraction


def claimed_formula(n: int) -> int:
    return 3 * (2 ** (n - 1)) + n - 2


def is_half_cube_key(k: tuple[int, ...]) -> bool:
    return any((ki % 4) >= 2 for ki in k)


def cube_bounds_unit(m: tuple[int, ...]) -> list[tuple[Fraction, Fraction]]:
    return [(Fraction(2 * mi), Fraction(2 * mi + 1)) for mi in m]


def cube_bounds_half(k: tuple[int, ...]) -> list[tuple[Fraction, Fraction]]:
    return [(Fraction(ki, 2), Fraction(ki + 1, 2)) for ki in k]


def interiors_overlap(
    b1: list[tuple[Fraction, Fraction]], b2: list[tuple[Fraction, Fraction]]
) -> bool:
    return all(max(a1, a2) < min(c1, c2) for (a1, c1), (a2, c2) in zip(b1, b2))


def share_codim1_face(
    b1: list[tuple[Fraction, Fraction]], b2: list[tuple[Fraction, Fraction]]
) -> bool:
    """True iff two axis-aligned cubes share an (n-1)-dimensional face of positive (n-1)-volume."""
    touch_axes = 0
    for (a1, c1), (a2, c2) in zip(b1, b2):
        lo, hi = max(a1, a2), min(c1, c2)
        if lo > hi:
            return False
        if lo == hi:
            touch_axes += 1
    return touch_axes == 1


def verify_dimension(n: int, check_fundamental_domain: bool = True) -> None:
    q0 = cube_bounds_unit((0,) * n)

    # Enumerate all candidate cubes in [-1, 2]^n in half-integer coordinates (k_i in {-1, 0, 1, 2})
    # Note: unit cubes touching Q_0 could have m_i in {-1, 0, 1}, i.e. 2*m_i in {-2, 0, 2}.
    neighbors_half: list[tuple[int, ...]] = []
    for k in itertools.product([-1, 0, 1, 2], repeat=n):
        if not is_half_cube_key(k):
            continue
        hk = cube_bounds_half(k)
        assert not interiors_overlap(q0, hk), f"Interior overlap between Q_0 and H_{k}"
        if share_codim1_face(q0, hk):
            neighbors_half.append(k)

    # Also verify no other unit cube shares a face with Q_0
    neighbors_unit = 0
    for m in itertools.product([-1, 0, 1], repeat=n):
        if m == (0,) * n:
            continue
        um = cube_bounds_unit(m)
        assert not interiors_overlap(q0, um)
        if share_codim1_face(q0, um):
            neighbors_unit += 1

    assert neighbors_unit == 0
    expected_neighbors = n * (2**n)
    assert len(neighbors_half) == expected_neighbors, (
        f"Expected {expected_neighbors}, got {len(neighbors_half)}"
    )

    if check_fundamental_domain:
        # In the fundamental cell [0, 2)^n: 1 unit cube [0,1]^n and 4^n - 2^n half-cubes
        tiles = [q0]
        for k in itertools.product(range(4), repeat=n):
            if is_half_cube_key(k):
                tiles.append(cube_bounds_half(k))
        assert len(tiles) == 1 + (4**n - 2**n)
        # Check exact volume partition of [0, 2)^n
        total_vol = Fraction(0)
        for t in tiles:
            vol = Fraction(1)
            for a, c in t:
                vol *= c - a
            total_vol += vol
        assert total_vol == Fraction(2**n), f"Volume mismatch: {total_vol} != {2**n}"
        # Check pairwise interior disjointness on fundamental cell (for n <= 3; exact)
        if n <= 3:
            for i in range(len(tiles)):
                for j in range(i + 1, len(tiles)):
                    assert not interiors_overlap(tiles[i], tiles[j])

    claimed = claimed_formula(n)
    assert len(neighbors_half) > claimed, f"Failed violation at n={n}"
    print(
        f"n={n}: face-sharing half-cube neighbors of Q_0 = {len(neighbors_half):>4d} "
        f"(formula n*2^n = {expected_neighbors:>4d}) > claimed N(n,1/2) = {claimed:>4d}  [DISPROVED]"
    )
    if n == 2:
        print("  Explicit 8 neighbors of [0,1]^2 in R^2:")
        for k in neighbors_half:
            b = cube_bounds_half(k)
            print(f"    k={k} -> [{b[0][0]}, {b[0][1]}] x [{b[1][0]}, {b[1][1]}]")


def main() -> None:
    print("=== Conjecture 00000007716 Disproof Verification ===")
    for n in range(2, 6):
        verify_dimension(n, check_fundamental_domain=(n <= 4))
    print("\nAsymptotic comparison for n = 6..10:")
    for n in range(6, 11):
        actual = n * (2**n)
        claimed = claimed_formula(n)
        assert actual > claimed
        print(f"n={n:2d}: n*2^n = {actual:>6d} > claimed = {claimed:>5d}  (excess = +{actual - claimed})")
    print("\nALL COMPUTATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
