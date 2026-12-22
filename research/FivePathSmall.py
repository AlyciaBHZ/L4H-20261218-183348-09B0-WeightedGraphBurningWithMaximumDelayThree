"""Finite five-path check at delay three. Run with Python 3, no dependencies.

For t <= 9 use the padded order floor(t^2/3). For 10 <= t <= 15
use full capacity and the short-pair argument in FivePathBurn.tex, so
only partitions into five parts each >= 3 need to be tested then.
A minimum path partition cannot have a link joining two path ends.
"""
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations, product


def profiles(n, count, low):
    if count == 1:
        if n >= low:
            yield (n,)
        return
    for a in range(low, n // count + 1):
        for rest in profiles(n - a, count - 1, a):
            yield (a,) + rest


def ordinary(slots, n):
    distributions = {(0,) * 5}
    for size in slots:
        distributions = {tuple(sorted(s[:i] + (s[i] + size,) + s[i+1:]))
                         for s in distributions for i in range(5)}
    for _ in range(sum(slots) - n):
        distributions = {tuple(sorted(s[:i] + (s[i] - 1,) + s[i+1:]))
                         for s in distributions for i in range(5) if s[i]}
    return distributions


def solves(parts, edges, deadline):
    """Exact radius-multiset recursion on a forest of joined paths."""
    n = sum(parts)
    neighbors = [[] for _ in range(n)]

    def join(a, b):
        neighbors[a].append(b)
        neighbors[b].append(a)

    offset = 0
    for length in parts:
        for u in range(offset, offset + length - 1):
            join(u, u + 1)
        offset += length
    for edge in edges:
        join(*edge)

    # Breadth-first number each component separately. The last uncovered
    # index is deepest in that component. Other components cannot be hit
    # by the same ball and need not enter the depth comparison.
    bfs = []
    index = [-1] * n
    parent = []
    for root in range(n):
        if index[root] >= 0:
            continue
        index[root] = len(bfs)
        parent.append(len(bfs))
        bfs.append(root)
        head = len(bfs) - 1
        while head < len(bfs):
            v = bfs[head]
            for w in neighbors[v]:
                if index[w] < 0:
                    index[w] = len(bfs)
                    parent.append(head)
                    bfs.append(w)
                else:
                    assert index[w] == parent[head]
            head += 1

    adjacent = [tuple(index[w] for w in neighbors[v]) for v in bfs]
    ancestors = list(range(n))
    balls = [1 << i for i in range(n)]
    # Two bits suffice for the number of remaining slots of a radius.
    steps = []
    slots = 0
    for radius in range((deadline - 1) // 3 + 1):
        unit = 1 << (2 * radius)
        slots += min(3, deadline - 3 * radius) * unit
        steps.append((unit, tuple(balls[u] for u in ancestors)))
        ancestors = [parent[u] for u in ancestors]
        bigger = balls.copy()
        for i, row in enumerate(adjacent):
            for j in row:
                bigger[i] |= balls[j]
        balls = bigger
    steps.reverse()

    @lru_cache(maxsize=16384)
    def visit(uncovered, left):
        if not uncovered:
            return True
        if not left:
            return False
        deepest = uncovered.bit_length() - 1
        for unit, covers in steps:
            if left & (3 * unit):
                if visit(uncovered & ~covers[deepest], left - unit):
                    return True
        return False

    result = visit((1 << n) - 1, slots)
    visit.cache_clear()
    return result


def connected(tree):
    seen = {0}
    for _ in range(4):
        for i, j in tree:
            if i in seen or j in seen:
                seen.update((i, j))
    return len(seen) == 5


def check_profile(parts, deadline, totals):
    starts = tuple(accumulate((0,) + parts[:-1]))
    failures = {}
    memo = {}
    for i, j in combinations(range(5), 2):
        a, b = parts[i], parts[j]
        bad = []
        for x, y in product(range(a), range(b)):
            u = min(x, a - 1 - x)
            v = min(y, b - 1 - y)
            if u == v == 0:
                continue
            edge = starts[i] + x, starts[j] + y
            # Single-link forests are isomorphic under path reversals
            # and permutations of equal-sized components. Keep ALL
            # endpoint positions on a failure for the eventual tree test.
            key = tuple(sorted(((a, u), (b, v))))
            if key not in memo:
                memo[key] = solves(parts, [edge], deadline)
                totals['calls'] += 1
            totals['links'] += 1
            if not memo[key]:
                bad.append(edge)
                totals['bad'] += 1
        if bad:
            failures[i, j] = bad

    for tree in combinations(failures, 4):
        if not connected(tree):
            continue
        totals['quotients'] += 1
        for edges in product(*(failures[pair] for pair in tree)):
            totals['trees'] += 1
            if not solves(parts, edges, deadline):
                raise AssertionError((deadline, parts, edges))


def check(deadline):
    slots = [2 * (i // 3) + 1 for i in range(deadline)]
    n = deadline**2 // 3 if deadline < 10 else sum(slots)
    low = 1 if deadline < 10 else 3
    separate = ordinary(slots, n)
    totals = Counter()
    for parts in profiles(n, 5, low):
        totals['profiles'] += 1
        if parts not in separate:
            totals['hard'] += 1
            check_profile(parts, deadline, totals)
    return (deadline, n) + tuple(totals[k] for k in
            ('profiles', 'hard', 'links', 'calls', 'bad', 'quotients', 'trees'))


if __name__ == '__main__':
    print('t n profiles hard links calls bad quotients trees', flush=True)
    for t in range(2, 16):
        print(*check(t), flush=True)
    print('All finite five-path checks passed.', flush=True)
