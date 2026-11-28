"""Verify the single-sector reduction and the first-contact formula in COLLISIONS.md."""
from ring import Growth, doubling

def interior(p):
    x,y = p
    return x > y > 0

def orbit(edge):
    images = set()
    for swap in (False, True):
        for xsign in (-1,1):
            for ysign in (-1,1):
                points = [(xsign*(y if swap else x), ysign*(x if swap else y)) for x,y in edge]
                images.add(tuple(sorted(points)))
    return images

def compare(n):
    fence,spurs,all_tips = doubling(n)
    full = Growth(fence|spurs, all_tips)
    sector = Growth(fence|spurs, {((n,n//2),0)})
    first = None
    for elapsed in range(1,n+2):
        full_edges = full.step()
        edges = sector.step()
        sector.tips = {t for t in sector.tips if interior(t[0])}
        reconstructed = set()
        for edge in edges:
            reconstructed.update(orbit(edge))
            for x,y in edge:
                if first is None and (y==0 or x<=y): first=elapsed
        assert reconstructed == full_edges, (n, elapsed, 'edges')
        assert sector.tips == {t for t in full.tips if interior(t[0])}, (n, elapsed, 'tips')
    expected = min(n//2, next(j for j in range(1,n+1) if (3*j+1)//2-2 >= n//2))
    assert first==expected
    assert len(edges)==2
    print(f'{n}: first contact after {first} steps; all segment sets match through {n+1} steps.',flush=True)

def check_crop_counterexample():
    fence,spurs,tips = doubling(16)
    full = Growth(fence|spurs,tips)
    lone = Growth(fence|spurs,{((16,8),0)})
    for _ in range(12):
        actual = full.step()
        independent = lone.step()
    west = ((23,1),(24,1))
    north = ((23,0),(23,1))
    assert west in actual and west in independent
    assert north in independent and north not in actual
    assert ((23,1),4) in full.tips and ((23,1),4) not in lone.tips

if __name__=='__main__':
    import sys
    check_crop_counterexample()
    for k in range(2,1+int(sys.argv[1] if len(sys.argv)>1 else 7)):
        compare(2**k)
