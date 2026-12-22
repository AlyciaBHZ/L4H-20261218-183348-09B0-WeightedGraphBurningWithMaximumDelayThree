"""Finite base for the five-path delay-three argument. Standard library only."""
from itertools import combinations_with_replacement

EXCEPTIONS = {
    (3, 3, 3, 4), (3, 3, 4, 4), (3, 4, 4, 4), (4, 4, 4, 4),
    (4, 4, 4, 6), (4, 4, 4, 8), (4, 4, 4, 13), (4, 4, 6, 6),
}


def partitions(total, bins, start=1):
    if bins == 1:
        if total >= start:
            yield (total,)
        return
    for first in range(start, total // bins + 1):
        for rest in partitions(total - first, bins - 1, first):
            yield (first,) + rest


def packable(slots, bins):
    """Sorted tuples of sums over all assignments of slots to bins."""
    reachable = {(0,) * bins}
    for d in slots:
        reachable = {tuple(sorted(a[:i] + (a[i] + d,) + a[i+1:]))
                     for a in reachable for i in range(bins)}
    return reachable


def ordinary(t=16):
    slots = [2 * (i // 3) + 1 for i in range(t)]
    total = sum(slots)
    five = packable(slots, 5)
    profiles = set(partitions(total, 5, 3))
    failures = profiles - five
    exceptions = {a for a in profiles if a[:4] in EXCEPTIONS}
    assert failures == exceptions, (sorted(failures-exceptions), sorted(exceptions-failures))
    print('deadline', t, 'capacity', total, 'ordinary profiles', len(profiles),
          'exceptions', len(failures))


def short_pairs(t=10):
    slots = [2 * (i // 3) + 1 for i in range(t)]
    total = sum(slots)
    print('deadline', t, 'capacity', total)
    # (short path, adjacent path, capacity reserved for both)
    for short, host, d in [(2, 5, 5), (1, 3, 3), (1, 4, 5), (1, 5, 5)]:
        rest = slots.copy()
        rest.remove(d)
        three = packable(rest, 3)
        slack = short + host - d
        requests = {a for a in partitions(total-short-host, 3)
                    if short == 2 or 2 not in a}
        covered = set()
        for a in three:
            for deleted in combinations_with_replacement(range(3), slack):
                b = list(a)
                for i in deleted:
                    b[i] -= 1
                covered.add(tuple(sorted(b)))
        assert requests <= covered, (short, host, sorted(requests-covered))
        print('pair', (short, host), 'reserved', d, 'residual profiles', len(requests))


if __name__ == '__main__':
    short_pairs()
    ordinary()
