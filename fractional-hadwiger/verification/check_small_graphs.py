#!/usr/bin/env python3
"""Exhaustive integer check of the cover lemma on all labeled graphs n <= 5.
This is a finite diagnostic, not a Lean run or the large graph construction.
"""
from itertools import combinations
from time import perf_counter


def vertices(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask ^= v


def audit(n):
    endpoints = list(combinations(range(n), 2))
    graphs = families = 0
    for g in range(1 << len(endpoints)):
        graphs += 1
        adj = [0] * n
        edges = []
        for i, (a, b) in enumerate(endpoints):
            if (g >> i) & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
                edges.append((1 << a) | (1 << b))

        def cross(a, b):
            return any(adj[x] & b for x in vertices(a))

        def touch(a, b):
            return bool(a & b) or cross(a, b)

        def max_cm(i, chosen, covered):
            ans = len(chosen)
            for j in range(i, len(edges)):
                e = edges[j]
                if not (e & covered) and all(cross(e, f) for f in chosen):
                    ans = max(ans, max_cm(j + 1, chosen + [e], covered | e))
            return ans
        cm = max_cm(0, [], 0)
        small = [1 << i for i in range(n)] + edges
        compat = [[touch(a, b) for b in small] for a in small]
        big = [s for s in range(1 << n) if s.bit_count() >= 3]

        def check(B):
            nonlocal families
            families += 1
            single = 0
            eligible = set()
            for e in B:
                if e.bit_count() == 1:
                    single |= e
                else:
                    eligible.add(e)
            for a, b in combinations(vertices(single), 2):
                e = (1 << a) | (1 << b)
                assert e in edges
                eligible.add(e)
            M, U = [], 0
            for e in sorted(eligible):
                if not e & U:
                    M.append(e)
                    U |= e
            assert all(e in edges for e in M)
            assert all(not (a & b) and cross(a, b) for a, b in combinations(M, 2))
            assert len(M) <= cm
            assert all(e & U for e in eligible)
            R = single & ~U
            assert R.bit_count() <= 1
            C = U | R
            assert C.bit_count() <= 2 * cm + 1
            assert all(e & C for e in B)
            assert all(e.bit_count() + 2 * (e & C).bit_count() >= 3 for e in B)
            assert all(s.bit_count() + 2 * (s & C).bit_count() >= 3 for s in big)

        def enumerate_families(chosen, options):
            check([small[i] for i in chosen])
            for p, i in enumerate(options):
                enumerate_families(chosen + [i], [j for j in options[p+1:] if compat[i][j]])
        enumerate_families([], list(range(len(small))))
    return graphs, families


if __name__ == '__main__':
    t = perf_counter()
    graphs = families = 0
    for n in range(1, 6):
        g, f = audit(n)
        graphs += g
        families += f
        print(f'PASS n={n}: {g} labeled graphs; {f} pairwise-touching small-set families', flush=True)
    print(f'PASS TOTAL: {graphs} labeled graphs; {families} families')
    print(f'Elapsed: {perf_counter()-t:.3f} s')
