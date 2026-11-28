"""Independently test the closed fence and an annular restart for A194435."""
from collections import Counter
import sys

D = ((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
def key(a, b):
    return (a,b) if a < b else (b,a)
def midpoint(a, b):
    return (a[0] + b[0], a[1] + b[1])
def move(a, d):
    return (a[0] + D[d][0], a[1] + D[d][1])
def rot(p, turns):
    for _ in range(turns):
        p = (-p[1], p[0])
    return p

def doubling(n):
    m = n//2
    assert n >= 4 and n & (n-1) == 0
    east = [(n-1-((y+m)%2),y) for y in range(-m,m+1)]
    diagonal = [(n-1,m)]
    for i in range(m-1):
        x,y = diagonal[-1]
        diagonal.extend([(x,y+1),(x-1,y+1)])
    rim, spurs, tips = set(),set(),set()
    for turn in range(4):
        for arc in (east,diagonal):
            points = [rot(p,turn) for p in arc]
            rim.update(key(a,b) for a,b in zip(points,points[1:]))
        for side in (-1,1):
            a = rot((n-1,side*m),turn)
            b = rot((n,side*m),turn)
            spurs.add(key(a,b))
            tips.add((b,2*turn))
    assert len(rim) == 8*n-8
    assert set(Counter(p for e in rim for p in e).values()) == {2}
    return rim, spurs, tips

class Growth:
    def __init__(self, occupied_edges, tips):
        self.points = {p for edge in occupied_edges for p in edge}
        self.midpoints = {midpoint(*e) for e in occupied_edges}
        self.tips = tips

    def step(self):
        proposed = {}
        for tip,d in self.tips:
            for turn in (-1,1):
                direction = (d+turn)%8
                end = move(tip,direction)
                proposed[key(tip,end)] = (end,direction)
        by_midpoint = Counter(midpoint(*e) for e in proposed)
        edges = {e for e in proposed if midpoint(*e) not in self.midpoints and by_midpoint[midpoint(*e)] == 1}
        arrivals = Counter(proposed[e][0] for e in edges)
        self.tips = {proposed[e] for e in edges if arrivals[proposed[e][0]] == 1 and proposed[e][0] not in self.points}
        self.points.update(p for e in edges for p in e)
        self.midpoints.update(midpoint(*e) for e in edges)
        return edges

def compare(limit):
    tips = {(D[i],i) for i in (1,3,5,7)}
    history = {key((0,0),p) for p,_ in tips}
    full = Growth(history,tips)
    ring = None
    for n in range(2,limit+1):
        added = full.step()
        history.update(added)
        if ring is not None:
            assert ring.step() == added, ('birth discrepancy',n)
            assert ring.tips == full.tips, ('tip discrepancy',n)
        if n>=4 and n & (n-1)==0:
            rim,spurs,tips = doubling(n)
            assert rim | spurs <= history
            assert full.tips == tips
            ring = Growth(rim|spurs,tips)
            print(f'Stage {n}: {len(rim)} fence edges, eight tips',flush=True)

if __name__=='__main__':
    compare(int(sys.argv[1]) if len(sys.argv)>1 else 256)
