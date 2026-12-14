#!/usr/bin/env python3
"""Exact finite model audit for the triangle local score. Python 3, no dependencies."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")

STAR = 0


def mask(xs):
    return sum(1 << x for x in xs)


def orientations(u, v, w, n):
    a, b, c = mask(u + v), mask(u + w), mask(v + w)
    cells = ((u, (a, b)), (v, (a, c)), (w, (b, c)))
    for flips in product(range(2), repeat=3):
        row = [STAR] * n
        for (cell, pair), flip in zip(cells, flips):
            for x in cell:
                row[x] = pair[flip]
        yield tuple(row)


def frames(n, d):
    for active in combinations(range(n), 3 * d):
        for tail in combinations(active[1:], d - 1):
            u = (active[0],) + tail
            r = tuple(x for x in active if x not in u)
            for tail_v in combinations(r[1:], d - 1):
                v = (r[0],) + tail_v
                yield u, v, tuple(x for x in r if x not in v)


def emit_score(h, x):
    emitted_labels = set(h) - {STAR}
    return sum((label >> x) & 1 for label in emitted_labels)


def score_row(h):
    emitted_labels = set(h) - {STAR}
    return tuple(sum((label >> x) & 1 for label in emitted_labels)
                 for x in range(len(h)))


def consistent_orientations(a, b, sample, n):
    assert a != b
    assert (a & b).bit_count() == (a & ~b).bit_count() == (b & ~a).bit_count()
    u, v, w = [tuple(x for x in range(n) if (m >> x) & 1)
               for m in (a & b, a & ~b, b & ~a)]
    return (h for h in orientations(u, v, w, n)
            if all(h[x] == y for x, y in sample))


def direct_argmin_labels(sample, n):
    observed = sorted({y for _, y in sample if y})
    if len(observed) <= 1:
        label = observed[0] if observed else STAR
        return tuple({label if (label >> x) & 1 else STAR} for x in range(n))
    h = tuple(consistent_orientations(*observed[:2], sample, n))
    assert h
    ans = []
    for x in range(n):
        best = min(emit_score(g, x) for g in h)
        ans.append({g[x] for g in h if emit_score(g, x) == best})
    return tuple(ans)


def finite_model(n=10, max_d=2, max_sample=3):
    # Reserve for a one-label witness: A (2d), labelled sample,
    # one query, and d exterior points, even with no accidental overlaps.
    assert n >= 3 * max_d + max_sample + 1
    hs = sorted({(STAR,) * n} |
                {h for d in range(1, max_d + 1)
                 for u, v, w in frames(n, d) for h in orientations(u, v, w, n)})
    scores = list(map(score_row, hs))
    index = {}
    for i, h in enumerate(hs):
        for x, y in enumerate(h):
            index.setdefault((x, y), []).append(i)
    for h, s in zip(hs, scores):
        assert all(0 <= b <= 2 and ((b == 0) == (y == STAR)) for y, b in zip(h, s))

    def exhaustive_argmin_labels(sample):
        # Independent baseline enumerates the actual class, rather than
        # reconstructing labels or using the proposed witness.
        candidates = min((index[z] for z in sample), key=len) if sample else range(len(hs))
        best = [3] * n
        labels = [set() for _ in range(n)]
        for i in candidates:
            h = hs[i]
            if not all(h[x] == y for x, y in sample):
                continue
            for x, val in enumerate(scores[i]):
                if val < best[x]:
                    best[x], labels[x] = val, {h[x]}
                elif val == best[x]:
                    labels[x].add(h[x])
        assert all(labels)
        return tuple(labels)

    exact = {}
    fixtures = [((), (STAR,) * n)]
    for d in range(1, max_d + 1):
        cell = tuple(tuple(range(i * d, (i+1) * d)) for i in range(3))
        fixtures.extend((cell, h) for h in orientations(*cell, n))
    sample_count = query_count = 0
    strata = set()
    for cells, target in fixtures:
        # Include a representative star location, all actual cells,
        # and all eight orientations. Repeats do not affect consistency.
        run_domain = range(min(n, 1 + sum(map(len, cells)))) if cells else range(n)
        for ell in range(max_sample + 1):
            for subset in combinations(run_domain, ell):
                observed = tuple((x, target[x]) for x in subset)
                fresh = direct_argmin_labels(observed, n)
                if observed not in exact:
                    exact[observed] = exhaustive_argmin_labels(observed)
                assert fresh == exact[observed], (cells, target, observed, fresh, exact[observed])
                seen = len({y for _, y in observed if y})
                strata.add(seen)
                for x, labels in enumerate(fresh):
                    cell = next((c for c in cells if x in c), ())
                    if not cell or set(cell).intersection(subset):
                        assert labels == {target[x]}
                    query_count += 1
                sample_count += 1
    assert strata == {0, 1, 2, 3}
    print(f"finite class={len(hs)}; targets={len(fixtures)}; samples={sample_count}; "
          f"distinct version spaces queried={len(exact)}; exact query checks={query_count}")


def compositions(d):
    for a in range(d + 1):
        for b in range(d - a + 1):
            for c in range(d - a - b + 1):
                yield (a, b, c, d-a-b-c)


def miss_union_bound():
    checks = 0
    for weights in compositions(5):
        for m in range(6):
            miss_mass_probability = [Fraction(0)] * 6
            den = 5 ** m
            for sample in product(range(4), repeat=m):
                p = Fraction(prod(weights[i] for i in sample), den)
                unseen = sum(weights[i] for i in range(1, 4) if i not in sample)
                miss_mass_probability[unseen] += p
            assert sum(miss_mass_probability) == 1
            for j in range(1, 5):
                eps = Fraction(j, 5)
                exact_tail = sum(miss_mass_probability[j+1:])
                union_bound = sum((1-Fraction(sum(weights[i] for i in key), 5)) ** m
                                  for d in range(1, 4)
                                  for key in combinations(range(1, 4), d)
                                  if sum(weights[i] for i in key) > j)
                assert exact_tail <= union_bound <= 7 * (1 - eps) ** m
                checks += 1
    print(f"rational missed-cell tails={checks}")


if __name__ == "__main__":
    finite_model()
    miss_union_bound()
