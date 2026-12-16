from fractions import Fraction
import itertools
import math
from operator import mul as imul

checks = 0

def ok(condition, message):
    global checks
    assert condition, message
    checks += 1

def multiply(a, b, p):
    out = {}
    for (e, c), (f, d) in itertools.product(a.items(), b.items()):
        key = tuple(x + y for x, y in zip(e, f))
        coefficient = c * d if p is None else c * d % p
        out[key] = out.get(key, 0) + coefficient
    return {e: c for e, c in out.items() if c}

def degree(poly):
    return max(map(sum, poly), default=0)

def value(poly, point, p):
    total = sum(
        c * math.prod(x**e for x, e in zip(point, exponent))
        for exponent, c in poly.items()
    )
    return total if p is None else total % p

def factor(i, S, p, n):
    zero = (0,) * n
    P = {zero: 1}
    for a in S:
        linear = {
            zero: -a,
            tuple(int(j == i) for j in range(n)): 1,
        }
        P = multiply(P, linear, p)
    return P

def monomials(n, d):
    if n == 1:
        return [(i,) for i in range(d + 1)]
    return [
        (i,) + tail
        for i in range(d + 1)
        for tail in monomials(n - 1, d - i)
    ]

def check_factor(P, i, S, q, points, p):
    ok(bool(P) and degree(P) == len(S), "coordinateFactor_spec")
    expected = set(itertools.product(
        *(S if j == i else range(q[j]) for j in range(len(q)))
    ))
    zeros = {x for x in points if value(P, x, p) == 0}
    other = math.prod(q[j] for j in range(len(q)) if j != i)
    ok(zeros == expected, "coordinateFactor_zero_filter")
    ok(len(expected) == len(S) * other, "gridCard_update")
    for x in points:
        direct = math.prod(x[i] - a for a in S)
        direct = direct if p is None else direct % p
        ok(value(P, x, p) == direct and (direct == 0) == (x[i] in S),
           "eval_coordinateFactor/eval_coordinateFactor_eq_zero")

# Exhaustive coefficient enumeration is intentionally limited to small spaces.
ENUM_CASES = [
    ((2, 2, 2), 2, 2),
    ((3, 3), 2, 3),
    ((2, 3), 2, None),
    ((3, 3), 2, None),
    ((3, 4), 3, None),
]

FACTOR_CASES = ENUM_CASES + [
    ((2, 3, 3), 2, 3),
    ((5, 5), 2, 5),
]

print(f"{'field':>5} {'grid':>12} {'degree':>6} "
      f"{'polynomials':>11} {'max Z/bound':>11}")
tested = products = factor_cases = 0
best = (0, 1)

for q, d, p in ENUM_CASES:
    n = len(q)
    points = list(itertools.product(*map(range, q)))
    N, m = math.prod(q), min(q)
    E = monomials(n, d)
    sums = tuple(map(sum, E))
    table = [
        [math.prod(x**e for x, e in zip(point, exponent))
         for exponent in E]
        for point in points
    ]
    ok(len(points) == len(set(points)) == N and
       all(all(x[j] in range(q[j]) for j in range(n)) for x in points),
       "grid/gridCard")

    alphabet = range(p) if p is not None else (-1, 0, 1)
    local = (0, 1)

    for C in itertools.product(alphabet, repeat=len(E)):
        if not any(C):
            continue
        deg = max((s for s, c in zip(sums, C) if c), default=0)
        vals = [sum(map(imul, C, row)) for row in table]
        if p is not None:
            vals = [v % p for v in vals]
        z = sum(v == 0 for v in vals)
        tested += 1

        ok(z * m <= deg * N, "zero-count degree bound")
        ok(deg >= m or z < N, "strict-threshold zero control")

        if deg and z * m * local[1] > local[0] * deg * N:
            local = (z * m, deg * N)
        if deg and z * m * best[1] > best[0] * deg * N:
            best = (z * m, deg * N)

        if tested % 997 == 0:
            P = {e: c for e, c in zip(E, C) if c}
            Q = {e: c for e, c in zip(E, C[1:] + C[:1]) if c}
            fv = [value(P, x, p) for x in points]
            for R in (Q, {}):
                H = multiply(P, R, p)
                rv = [value(R, x, p) for x in points]
                hv = [value(H, x, p) for x in points]
                joint = sum(a == 0 and b == 0 for a, b in zip(fv, rv))
                ok(hv.count(0) == fv.count(0) + rv.count(0) - joint,
                   "zeroCount_mul")
                if R:
                    ok(bool(H) and degree(H) == degree(P) + degree(R),
                       "totalDegree_mul_eq")
                    ok(hv.count(0) * m <= degree(H) * N, "product bound")
                products += 1

    label = "Q" if p is None else f"F{p}"
    print(f"{label:>5} {str(q):>12} {d:>6} {tested:>11} "
          f"{str(Fraction(*local)):>11}")

for q, _, p in FACTOR_CASES:
    n = len(q)
    i = min(range(n), key=q.__getitem__)
    m, N = min(q), math.prod(q)
    points = list(itertools.product(*map(range, q)))
    f = factor(i, range(m - 1), p, n)
    g = factor(i, range(m), p, n)

    check_factor(f, i, range(m - 1), q, points, p)
    check_factor(g, i, range(m), q, points, p)

    zf = sum(value(f, x, p) == 0 for x in points)
    zg = sum(value(g, x, p) == 0 for x in points)
    ok(zf == (m - 1) * N // m and N % m == 0 and
       m * zf == degree(f) * N,
       "coordinate_factor_sharp: erased factor")
    ok(zg == N and m * zg == degree(g) * N,
       "coordinate_factor_sharp: full factor")
    factor_cases += 2

print(f"\nSUMMARY: {tested} nonzero polynomials, {products} product checks, "
      f"{factor_cases} sharp coordinate-factor checks, {checks} assertions")
print(f"maximum observed Z/bound ratio: {Fraction(*best)}")
