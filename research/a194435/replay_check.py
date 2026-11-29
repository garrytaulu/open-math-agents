"""Independently compare the replay with the original chamber at every round."""
from chamber import D, chamber, stages
from ring import key


def audit(period, side, size, block):
    history, roots, _ = chamber(size, side)
    keep = lambda t, p, d, family: family
    full = stages(history, roots, keep)
    width = period//2-1 if side == "axial" else period-2

    def gap(t, p):
        return t-p[0] if side == "axial" else 3*t//2-sum(p)

    def frontier(t, tips):
        return {p: v for p, v in tips.items() if gap(t, p) == 0}

    start = block-period+8
    for t, _, tips in full:
        if t == start:
            break
    # Obtain these exact roots directly here; the window verifier uses Pascal row 4.
    roots = frontier(start, tips)
    old = {key(p, (p[0]-D[d][0], p[1]-D[d][1])) for p, (d, _) in roots.items()}
    replay = stages(old, roots, keep, start=start)
    for t in range(start+1, block+period+1):
        _, actual_edges, actual_tips = next(full)
        _, replay_edges, replay_tips = next(replay)
        old.update(replay_edges)
        if t > block:
            def in_band(tips):
                return {p: v for p, v in tips.items() if gap(t,p) <= width}
            def births(edges):
                return {e for e,items in edges.items() if any(gap(t,q) <= width for q,_,_ in items)}
            assert in_band(actual_tips) == in_band(replay_tips), (side,size,block,t,"tips")
            assert births(actual_edges) == births(replay_edges), (side,size,block,t,"sticks")
        relative = t-(block-period)
        if 8 < relative <= period and relative & (relative-1) == 0:
            replay = stages(old, frontier(t, replay_tips), keep, start=t)


def check_erased_history():
    for side, when, tip in (("axial", 21, (14,-10)), ("sloping", 20, (9,13))):
        old, roots, fork = chamber(32, side)
        def name(t, p, d, family):
            return family or (t == 1 and p == (0,0) and d == fork)
        original = stages(old, roots, name)
        for t, _, tips in original:
            if t == 16:
                break
        def on_front(p):
            return p[0] == 16 if side == "axial" else sum(p) == 24
        roots = {p: state for p, state in tips.items() if on_front(p)}
        spurs = {key(p, (p[0]-D[d][0], p[1]-D[d][1])) for p,(d,_) in roots.items()}
        erased = stages(spurs, roots, name, start=16)
        for t in range(17, when+1):
            _, _, actual = next(original)
            _, _, naive = next(erased)
        assert naive[tip][1] and not actual.get(tip, (0,False))[1]


if __name__ == "__main__":
    check_erased_history()
    for side in ("axial","sloping"):
        for period in (16,32,64,128):
            for block in (period,2*period):
                audit(period,side,period,block)
            print(side, period, "every birth and tip matched in both blocks", flush=True)
