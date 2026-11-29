"""Compare translated two-root chambers with labelled descendants in A194435."""

import argparse
from collections import Counter, defaultdict
from ring import D, key, midpoint, move


def chamber(size, side):
    """Return the old fence, live roots and the heading of the named first stick."""
    if side == "axial":
        base = [(-1 - y % 2, y) for y in range(-2 * size, 1)]
        roots = [(0, 0), (0, -2 * size)]
        incoming, fork = 0, 7
    elif side == "sloping":
        base = [(-1, -1)]
        for i in range(size):
            base.extend([(-2 - i, -1 + i), (-2 - i, i)])
        roots = [(0, 0), (-size, size)]
        incoming, fork = 1, 2
    else:
        raise ValueError(side)

    history = {key(a, b) for a, b in zip(base, base[1:])}
    dx, dy = D[incoming]
    for x, y in roots:
        history.add(key((x - dx, y - dy), (x, y)))
    tips = {p: (incoming, None) for p in roots}
    return history, tips, fork


def stages(history, tips, label, start=0):
    """Yield accepted physical segments, all their proposers, and the new live tips."""
    occupied = {p for edge in history for p in edge}
    blocked = {midpoint(*edge) for edge in history}
    t = start
    while True:
        t += 1
        proposals = defaultdict(list)
        for p, (incoming, family) in tips.items():
            for d in ((incoming + 1) % 8, (incoming - 1) % 8):
                q = move(p, d)
                proposals[key(p, q)].append((q, d, label(t, p, d, family)))

        counts = Counter(midpoint(*edge) for edge in proposals)
        edges = {
            edge: items for edge, items in proposals.items()
            if midpoint(*edge) not in blocked and counts[midpoint(*edge)] == 1
        }
        arrivals = defaultdict(list)
        for items in edges.values():
            for q, d, family in items:
                arrivals[q].append((d, family))

        # Both endpoints of a two-way proposal were already occupied sources.
        tips = {q: items[0] for q, items in arrivals.items()
                if q not in occupied and len(items) == 1}
        yield t, edges, tips
        occupied.update(q for edge in edges for q in edge)
        blocked.update(midpoint(*edge) for edge in edges)


def isolated(size, side):
    history, tips, fork = chamber(size, side)

    def label(t, p, d, family):
        return family or (t == 1 and p == (0, 0) and d == fork)

    shape = set()
    for t, edges, tips in stages(history, tips, label):
        shape.update((t, edge) for edge, items in edges.items()
                     if any(family for _, _, family in items))
        if not any(family for _, family in tips.values()):
            return shape, t
        if t == 2 * size - 1:
            raise AssertionError(("family still active", size, side, t))


def compare(count):
    """Compare complete labelled space-time shapes, starting from the original X."""
    tips = {D[d]: (d, None) for d in (1, 3, 5, 7)}
    history = {key((0, 0), p) for p in tips}

    def label(t, p, d, family):
        a = (t - 1) // 2
        if t % 2 and p == (2 * a, a) and d == 7:
            return a, "axial"
        if a >= 1 and t % 2 == 0 and p == (2 * a + 1, a + 1) and d == 2:
            return a, "sloping"
        return family

    observed = defaultdict(set)
    for t, edges, tips in stages(history, tips, label, start=1):
        for edge, items in edges.items():
            for _, _, family in items:
                if family is None:
                    continue
                a, side = family
                k = int(side == "sloping")
                relative = tuple((x - 2 * a - k, y - a - k) for x, y in edge)
                observed[family].add((t - 2 * a - k, relative))
        if t == 4 * count:
            assert not any(f and f[0] <= count for _, f in tips.values())
            break

    cache = {}
    for a in range(1, count + 1):
        size = a & -a
        for side in ("axial", "sloping"):
            if (size, side) not in cache:
                cache[size, side] = isolated(size, side)[0]
            assert observed[a, side] == cache[size, side], (a, side)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compare", type=int, default=0, metavar="PAIRS")
    parser.add_argument("--max-size", type=int, default=32)
    args = parser.parse_args()
    if args.compare:
        compare(args.compare)
        print("Matched every edge and birth time for pairs 1 through", args.compare)
    print("size last-age axial-edges sloping-edges")
    size = 1
    while size <= args.max_size:
        counts = []
        for side in ("axial", "sloping"):
            shape, stop = isolated(size, side)
            assert max(t for t, edge in shape) == stop == 2 * size - 1
            counts.append(len(shape))
        print(size, 2 * size - 1, *counts, flush=True)
        size *= 2
