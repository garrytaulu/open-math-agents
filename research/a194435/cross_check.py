"""Compare every occupied point, diagonal and tip against the block verifier."""
import sys
import subprocess
from ring import D, key, Growth

def check(executable):
    tips = {(D[i], i) for i in (1,3,5,7)}
    history = {key((0,0),p) for p,_ in tips}
    full = Growth(history,tips)
    for n in range(2,257):
        history.update(full.step())
        if n & (n-1): continue
        from_edges = {p:1 for edge in history for p in edge}
        for (x,y),(u,v) in history:
            if x == u or y == v: continue
            lower_left = (x,min(y,v))
            slope = 2 if y < v else 4
            from_edges[lower_left] = from_edges.get(lower_left,0) | slope
        for p,d in full.tips:
            from_edges[p] |= (d+1) << 3
        lines = subprocess.check_output([executable,str(n.bit_length()-1),'--dump'],text=True).splitlines()
        from_blocks = {}
        for line in lines:
            if line.startswith('cell '):
                _,x,y,v = line.split()
                from_blocks[int(x),int(y)] = int(v)
        assert from_blocks == from_edges, n
        print(f'Stage {n}: all {len(from_edges)} nonempty cell states agree.')

if __name__=='__main__':
    check(sys.argv[1])
