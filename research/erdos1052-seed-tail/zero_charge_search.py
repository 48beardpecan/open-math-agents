#!/usr/bin/env python3
"""Generate exact H4 witness prices for the exponent-seven c=0 branches."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
from time import monotonic
import json

from sympy import isprime

EXCLUDED = (23, 137, 547)
MERSENNE_EXPONENTS = (2, 3, 5, 7, 13, 17, 19, 31, 61)
ROOTS = {
    "full17": (48, 17, 65536, (5, 11, 13, 17)),
    "19": (47, 19, 262144, (11, 13, 17, 19)),
    "43": (46, 43, 8388608, (5, 13, 17, 31, 43)),
    "67": (45, 67, 16777216, (5, 11, 13, 61, 67)),
}


@lru_cache(maxsize=1_000_000)
def prime(q):
    return bool(isprime(q))


def subsets(X, H):
    vals = [(1, 0)]
    for i, p in enumerate(X):
        vals += [(d*p, mask | (1 << i)) for d, mask in vals if d*p <= H]
    return vals


def candidates(vals, b, H):
    found = []
    for d, mask in vals:
        for k in range(max(1, ((b+1)//d).bit_length()), ((H+1)//d).bit_length()):
            q = (d << k) - 1
            if b < q <= H and prime(q):
                found.append((q, k, mask))
    return sorted(found)


def tail(z, H, n, cs, preference):
    e = next(e for e in MERSENNE_EXPONENTS if 2**e-1 >= z)
    base = F(2, H - 1)

    # For each subset of labels, the smallest prime sets its largest price.
    first = {}
    for q, _, mask in cs:
        if q >= z and mask:
            first.setdefault(mask, q)
    constraints = [(tuple(i for i in range(n) if mask >> i & 1), F(2, q-1))
                   for mask, q in first.items()]

    costs = [base] * n
    for ids, required in constraints:
        shortfall = required - sum(costs[i] for i in ids)
        if shortfall > 0:
            i = max(ids, key=lambda i: (preference[i], costs[i]))
            costs[i] += shortfall

    # Later payments can make an earlier payment redundant. Lower each price
    # exactly to the largest remaining requirement that contains its label.
    by_label = [[(ids, required) for ids, required in constraints if i in ids]
                for i in range(n)]
    for i in sorted(range(n), key=costs.__getitem__, reverse=True):
        lower = max((required-sum(costs[k] for k in ids if k != i)
                     for ids, required in by_label[i]), default=base)
        costs[i] = max(base, lower)
    assert all(sum(costs[i] for i in ids) >= required for ids, required in constraints)

    total = F(1, max(2097153, min(H, 6*z-1))) + F(8, 3*(2**e-2)) + sum(costs)
    return total, [z, H, e, [(x.numerator, x.denominator) for x in costs]]


def cutoff(b, D, X, headroom=1):
    gap = 1 - F(D, 6*prod(X)) - F(1, 2**100)
    if gap <= 0:
        return None, None
    num = len(X)
    maxH = max(b+2, 2 + ((4*num+12)*headroom*gap.denominator)//gap.numerator)
    vals = subsets(X, (maxH+1)//2)
    seed = min((6*d-1 for d, _ in vals
                if b < 6*d-1 <= maxH and ((6*d-1) % 2097152 == 1) and prime(6*d-1)),
               default=maxH+1)
    H = min(maxH, seed-1)
    if H <= b:
        return None, None
    cs = candidates(vals, b, H)
    if H not in (c[0] for c in cs):
        z_end = H
    else:
        z_end = H + 1
    preference = [0]*num
    for q, _, mask in cs:
        for i in range(num):
            if mask >> i & 1:
                preference[i] += 1
    zs = [b+1] + [q+1 for q,_,_ in cs] + [z_end]
    # A fitting probe may move before a Mersenne prime boundary. Exact bisection
    # samples and retains a valid upper endpoint even if price assignment changes.
    lo, hi = 0, len(zs)-1
    best, plan = tail(zs[hi], H, num, cs, preference)
    if best >= gap:
        return None, None
    while lo < hi:
        mid = (lo+hi)//2
        v, p = tail(zs[mid], H, num, cs, preference)
        if v < gap:
            hi = mid
            plan = p
        else:
            lo = mid+1
    return plan, [(q,k,mask) for q,k,mask in cs if q < plan[0] and q not in EXCLUDED]


class Search:
    def __init__(self, seconds, headroom):
        self.headroom = headroom
        self.end = monotonic() + seconds
        self.data = {}
        self.calls = self.finished = 0
        self.max_h = 0
        self.max_depth = 0

    def visit(self, state, depth):
        l,b,D,X = state
        self.calls += 1
        self.max_depth = max(depth, self.max_depth)
        if monotonic() > self.end:
            raise TimeoutError(state)
        if state in self.data:
            return
        if l == 0:
            raise ArithmeticError("fuel exhausted", state)
        if 6*prod(X) <= D:
            self.data[state] = [None, []]
            self.finished += 1
            return
        cert, children = cutoff(b,D,X,self.headroom)
        if cert is None:
            raise ArithmeticError("no cutoff", state)
        self.max_h = max(cert[1], self.max_h)
        child_keys = []
        for q,k,mask in children:
            x = tuple(sorted([p for i,p in enumerate(X) if not (mask >> i & 1)] + [q]))
            c = (l-1, q, D << k, x)
            self.visit(c,depth+1)
            child_keys.append(c)
        self.data[state] = [cert, child_keys]
        self.finished += 1


def main():
    ap = ArgumentParser()
    ap.add_argument("root", choices=ROOTS)
    ap.add_argument("--seconds", type=int, default=60)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--headroom", type=int, default=1)
    args = ap.parse_args()
    s = Search(args.seconds, args.headroom)
    print("root", args.root, ROOTS[args.root], flush=True)
    try:
        s.visit(ROOTS[args.root], 0)
        print("DONE", end=" ")
    except (ArithmeticError, TimeoutError) as e:
        print(type(e).__name__, str(e), end=" ")
    print(f"calls {s.calls}, completed {s.finished}, max H {s.max_h}, max depth {s.max_depth}", flush=True)
    if args.output:
        args.output.write_text(json.dumps(list(s.data.items()), separators=(",", ":")))


if __name__ == "__main__":
    main()
