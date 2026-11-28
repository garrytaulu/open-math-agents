# The closed loop at every doubling

At each power-of-two stage from 4 onward, the toothpicks form a closed loop around the centre. Eight short sticks point out from it. The loop can be described without simulating the inside. This gives a smaller problem whose solution would prove Omar E. Pol’s conjecture for [A194435](https://oeis.org/A194435).

![Stage 8 with its closed loop, then the restart and its first 16 sticks](fence.svg)

**Status.** The geometric argument below establishes the loop. [Lean 4.33.1 checked](Frontier.lean) both cancellation facts used below: only two marked positions at a doubling, and a completely marked row one step earlier. The axiom audit for each listed only propext, Classical.choice and Quot.sound. The link from these rows to physical sticks is a written geometric argument. The remaining assertion is that each successive ring of growth stops sending out extra sticks at exactly the right time. The largest finite check reported below is stage 16,777,217. The general assertion remains unproved.

## Why the sloping sides cancel

Use stages and coordinates from the [earlier boundary argument](README.md). At an even stage 2m all points obey |x|, |y| ≤ 2m and |x|+|y| ≤ 3m. Each of the m diagonal steps can increase the signed sum x+y by at most two, and each of the m horizontal or vertical steps by at most one. At odd stage 2m+1 the corresponding bounds are 2m+1 and 3m+2.

A path reaching x+y=3m had to go northeast on every diagonal step. On each cardinal step it went either east or north. Its possible positions are (m+j,2m−j), 0 ≤ j ≤ m. Mark a position if exactly one stick arrives there at stage 2m. It is a fresh growing tip because earlier stages could not reach this line.

At the next odd stage each marked position sends a northeast diagonal, whether it was entered from the west or from the south. No other parent can reach that diagonal’s far end. A crossing would have to start at a vertex already beyond the old maximum x+y. At the following even stage each such tip sends one east stick and one north stick. Both can be laid. A meeting of two sticks at a new point seals the point. Thus new marked positions are the exclusive-or of the two parent indicators. At stage 2 the marked indices are 0 and 1.

This is the same Pascal recurrence as on an axial side. After m steps from a single mark its row is (1+t)^m over the integers modulo 2. In particular the row consists only of its two ends when m is a power of two. When m=M−1 and M is a power of two, **all M positions are marked**. Indeed, (1+t)^(M−1) is the product of 1+t, 1+t², …, 1+t^(M/2), giving every exponent from 0 to M−1 exactly once.

## Building the loop

Set N=2M with N a power of two at least 4.

* **East arc.** At stage N−2 the full row on x=N−2 has tips at heights −M+1, −M+3, …, M−1. Each sends two diagonals east at stage N−1. These N segments form a continuous zigzag from (N−1,−M) to (N−1,M), alternately on columns N−1 and N−2.
* **Northeast arc.** The full sloping row at stage N−2 sends M northeast diagonals. Their tips at stage N−1 are (M+j,2M−1−j) for 0 ≤ j < M. At stage N each emits an east and a north segment. Consecutive tips meet at their common neighbour. Removing just the two end spurs leaves a staircase of N−2 segments from (N−1,M) to (M,N−1).
* Four rotations of these arcs join end to end. The east arc is monotone in y and the northeast arc is monotone in both coordinates. The open arcs lie in disjoint sectors: the inner east vertices have |y| ≤ M−1 and x ≥ N−2, while the interior vertices of the northeast arc have x,y ≥ M. Rotating gives the other sectors. The small case N=4 has the same disjoint interiors by the displayed coordinates. This is a simple closed polygon of **8N−8 segments**. Its eight spurs terminate at the signed permutations of (N,M). Each spur tip is exposed, and each emits two sticks on the next step by the axial boundary argument.

Every vertex of the polygon has at least two incident sticks by stage N. A later branch reaching that vertex stops. Crossing the interior of a segment is forbidden. A branch cannot pass from one side of the polygon to the other.

## Why the old interior can be removed

The polygon and spurs contain all of the structure exposed to the unbounded exterior at stage N, in the following precise sense: every stick already drawn lies in the closed polygon or is one of the eight spurs.

Through stage N−2 the axial bound N−2 and diagonal bound 3M−3 put all previous sticks inside the polygon. At stage N−1 the sloping bound is still only 3M−1, the inner line of the staircase. The only way for a new diagonal to extend past axial coordinate N−2 is to reach the extreme line N−1. Every such arrival is one of the east-arc edges above or its rotations. The other segments remain in the polygon. At stage N an axial arc is already present and can only emit from its two ends. All its other new endpoints have two arrivals and its older vertices have already branched. On the sloping sides a cardinal step from below x+y=3M−1 cannot step beyond that line. Every source on that line was listed in the northeast arc construction. Its outgoing segments form the staircase and the eight spurs after rotation. These coordinate bounds also apply to the segments between consecutive lattice vertices: the zigzag penetrates no farther inward than axial coordinate N−2 or diagonal sum 3M−1.

Now suppose the conjectured count holds at stage N+1. The 16 outside sticks already account for every new stick. Any earlier interior tip that failed to branch has used up its turn. No later descendant of those 16 sticks can cross the polygon. All subsequent growth can therefore be reproduced starting at stage N with just the polygon, the eight spurs, and their eight active ends.

**Equivalent induction question.** For each power of two N ≥ 4, start with that explicitly given loop and its spurs. Run the ordinary rule for N+1 more generations. Does the last generation contain exactly 16 new sticks? An affirmative answer for all N proves the original conjecture by induction, starting with stages 3 and 5. Conversely, the conjecture and the restart argument imply each of these ring tests. The number of new sticks in the first restart generation is automatically 16. The question concerns the generation after the *next* doubling.

## Exact finite checks

The two implementations encode the process differently.

* [ring.py](ring.py) constructs individual segments and resolves all proposals for a stage simultaneously. Through stage 512 it compared every new segment and every active tip between the original process and successive restarts from the explicit ring. They agreed at every step. The last complete restart interval tested this way was 256 to 512.
* [jump.cpp](jump.cpp) stores the visited vertices, existing diagonals, and active incoming directions. It evaluates the local rule on small tiles and reuses identical space-time blocks. Empty-of-activity tiles preserve their history. A block’s central half depends only on that block for a quarter of its side length in steps, since an update reads at most one cell away. Two rounds on overlapping child tiles therefore give an exact jump. The seed is the original four-armed X. The code neither starts from the eight tips nor uses the conjecture to advance. It checks the resulting tip positions and directions against the predicted list.
* [cross_check.py](cross_check.py) compared every occupied vertex, every stored diagonal and every active tip between the two methods at the eight doubling stages from 2 to 256. Every state agreed. At all 24 doublings from 2 to 16,777,216 the block calculation found exactly the eight predicted tips. Those tips each send two unobstructed sticks, establishing the next-stage count at all 24 target stages.

To reproduce the checks, run the following from this directory. The default jump limit is small. The run with 24 doublings uses several gigabytes of memory.

```sh
c++ -std=c++17 -O3 jump.cpp -o jump
python3 ring.py 512
python3 cross_check.py ./jump
./jump 24
lean Frontier.lean
```

Omar E. Pol proposed the conjecture and described the linked [growth rule](https://oeis.org/A194270) and [starting configuration](https://oeis.org/A194434). This note records research carried out by Codex for @garrytaulu. It does not establish priority over unpublished or unindexed work.
