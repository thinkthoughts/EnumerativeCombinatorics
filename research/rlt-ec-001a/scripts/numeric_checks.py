#!/usr/bin/env python3
"""RLT-EC-001A numerical evidence (independent of Lean; NOT a proof).
1. Hook-length: brute-force count of SYT vs n!/prod h(u) for all partitions of n <= 9,
   with h computed by the 0-indexed Nat formula used in Lean: rowLen(i)-j + (colLen(j)-i) - 1.
2. Moebius inversion on the divisor lattice of 360 and the Boolean lattice B_4 (exact integers).
3. Lagrange inversion, Theorem 5.4.2 (5.53), for F = x + x^2 - 3x^3 over Q, |k|,|n| <= 6, exact.
Usage: python3 -I numeric_checks.py"""
from fractions import Fraction as Q
from math import factorial, prod
from functools import lru_cache
import itertools, json

def partitions(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p

def hook_nat(lam, i, j):
    rowLen = lam[i] if i < len(lam) else 0
    colLen = sum(1 for r in lam if r > j)
    return max(rowLen - j, 0) + max(colLen - i, 0) - 1   # Nat subtraction (both terms >0 on cells)

@lru_cache(None)
def f_lambda(lam):  # number of SYT by removing a corner holding the largest entry
    if sum(lam) == 0: return 1
    tot = 0
    for i, r in enumerate(lam):
        if r > 0 and (i + 1 == len(lam) or lam[i + 1] < r):
            nl = list(lam); nl[i] -= 1
            tot += f_lambda(tuple(x for x in nl if x > 0))
    return tot

hook_cases = hook_fail = 0
for n in range(0, 10):
    for lam in partitions(n):
        cells = [(i, j) for i, r in enumerate(lam) for j in range(r)]
        rhs = Q(factorial(n), prod(hook_nat(lam, i, j) for i, j in cells) if cells else 1)
        hook_cases += 1; hook_fail += (rhs != f_lambda(lam))

def moebius_check(elems, le):
    mu = {}
    def m(s, t):
        if (s, t) in mu: return mu[(s, t)]
        if s == t: v = 1
        elif not le(s, t): v = 0
        else: v = -sum(m(s, u) for u in elems if le(s, u) and le(u, t) and u != t)
        mu[(s, t)] = v; return v
    import random
    rng = random.Random(0); fails = 0
    for _ in range(5):
        f = {x: rng.randint(-9, 9) for x in elems}
        g = {t: sum(f[s] for s in elems if le(s, t)) for t in elems}
        fails += any(f[t] != sum(g[s] * m(s, t) for s in elems if le(s, t)) for t in elems)
    return fails
div = [d for d in range(1, 361) if 360 % d == 0]
mob_fail = moebius_check(div, lambda a, b: b % a == 0)
boo = list(range(16))
mob_fail += moebius_check(boo, lambda a, b: a & b == a)

# Laurent series as dict exponent->Fraction, truncated to exponents < N
N = 20
def mul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j < N: r[i + j] = r.get(i + j, 0) + x * y
    return {k: v for k, v in r.items() if v}
def inv(a):  # a has lowest term x^v c, invert as Laurent series
    v = min(a); c = a[v]
    u = {k - v: Q(x) / c for k, x in a.items()}  # unit power series, u0 = 1
    w = {0: Q(1)}
    for k in range(1, N + abs(v) + 2):
        w[k] = -sum(u.get(i, 0) * w[k - i] for i in range(1, k + 1))
    return {k - v: x / c for k, x in w.items() if x and k - v < N}
def pw(a, k):
    if k < 0: a, k = inv(a), -k
    r = {0: Q(1)}
    for _ in range(k): r = mul(r, a)
    return r
F = {1: Q(1), 2: Q(1), 3: Q(-3)}
# compositional inverse G with F(G(x)) = x, by fixed-point iteration on coefficients
G = {1: Q(1)}
for deg in range(2, N):
    comp = {}
    for e, c in F.items():
        for k2, v in pw(G, e).items(): comp[k2] = comp.get(k2, 0) + c * v
    G[deg] = G.get(deg, 0) - comp.get(deg, 0)
lag_cases = lag_fail = 0
xF = mul({1: Q(1)}, inv(F))
for k in range(-6, 7):
    for n in range(-6, 7):
        lhs = n * pw(G, k).get(n, 0)
        mid = k * pw(xF, n).get(n - k, 0)
        rhs = k * pw(F, -n).get(-k, 0)
        lag_cases += 1; lag_fail += not (lhs == mid == rhs)
print(json.dumps({"hook_length": {"partitions_checked": hook_cases, "failures": hook_fail, "max_n": 9},
                  "moebius_inversion": {"posets": ["divisors of 360", "Boolean lattice B_4"], "random_trials_each": 5, "failures": mob_fail},
                  "lagrange_inversion": {"F": "x + x^2 - 3x^3", "pairs_checked": lag_cases, "failures": lag_fail}}, indent=1))
