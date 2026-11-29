"""Finite local checks for the moving frontier of A194435. Run with Python 3."""
from itertools import product
from chamber import D, chamber, stages
from ring import key


def simulate(side, period, bits, named=False):
    axial = side == "axial"
    spacing = period if axial else period // 2
    heading = 0 if axial else 1
    roots = {}
    for i, marked in bits.items():
        if marked:
            p = (0, i*spacing) if axial else (i*spacing, -i*spacing)
            roots[p] = heading, (not named or i == 0)
    dx, dy = D[heading]
    edges = {key(p, (p[0]-dx, p[1]-dy)) for p in roots}
    return stages(edges, roots, lambda t, p, d, family: family)


def masks(indices, fixed=()):
    free = sorted(set(indices) - set(fixed))
    for values in product((False, True), repeat=len(free)):
        yield {**dict.fromkeys(fixed, True), **dict(zip(free, values))}


def check_block(side, period):
    axial = side == "axial"
    p = period if axial else period // 2
    width = period//2 - 1 if axial else period - 2
    # A cell update has coordinate dependence at most two per round.
    indices = [i for i in range(-2*period, 3*period)
               if -2*period <= i*p <= p-1+2*period]
    count = 0
    for bits in masks(indices):
        for t, _, tips in simulate(side, period, bits):
            if t % 4 in (0, 1):
                for (x, y), _ in tips.items():
                    j = y if axial else x
                    gap = t-x if axial else 3*t//2-x-y
                    if 0 <= j < p:
                        assert gap != (1 if axial else 2)
            if t == period:
                break
        for (x, y), (d, _) in tips.items():
            j = y if axial else x
            gap = t-x if axial else 3*t//2-x-y
            if 0 <= j < p and gap <= width:
                assert gap == 0 and d == (0 if axial else 1)
                assert j % p == (p//2 if axial else 0)
        count += 1
    return count


def check_filled_neighbours(side):
    p = 8 if side == "axial" else 4
    # A tip from the named root at time 5 is within 5 coordinate units.
    indices = [i for i in range(-15, 16) if abs(i*p) <= 15]
    count = 0
    for bits in masks(indices, fixed=(-1, 0, 1)):
        for t, _, tips in simulate(side, 8, bits, named=True):
            if t == 5:
                break
        for (x, y), (_, family) in tips.items():
            gap = t-x if side == "axial" else 3*t//2-x-y
            width = 3 if side == "axial" else 6
            if family and gap <= width:
                assert gap == 0
        count += 1
    return count


def check_chamber(side, size):
    history, roots, fork = chamber(size, side)
    def label(t, p, d, family):
        return family or (t == 1 and p == (0, 0) and d == fork)
    width = 3 if side == "axial" else 6
    for t, _, tips in stages(history, roots, label):
        if t == 2*size-3:
            for (x, y), (_, named) in tips.items():
                gap = t-x if side == "axial" else 3*t//2-x-y
                assert not (named and 0 < gap <= width)
            break


def first_departure_last_live(side, size):
    history, roots, _ = chamber(size, side)
    source, heading = ((1, -1), 6) if side == "axial" else ((0, 1), 3)
    def label(t, p, d, family):
        return family or (t == 2 and p == source and d == heading)
    last = 0
    for t, _, tips in stages(history, roots, label):
        if any(named for _, named in tips.values()):
            last = t
        elif t >= 2:
            return last


if __name__ == "__main__":
    for side in ("axial", "sloping"):
        print(side, "eight-round masks", check_block(side, 8), flush=True)
        print(side, "five-round masks", check_filled_neighbours(side), flush=True)
        for size in (2, 4, 8, 16, 32, 64, 128):
            check_chamber(side, size)
        last = first_departure_last_live(side, 64)
        assert last == (94 if side == "axial" else 62)
        print(side, "first departure at size 64, last live round", last)
