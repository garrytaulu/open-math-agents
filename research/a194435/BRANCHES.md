# How long can a side branch live?

In [Omar E. Pol's toothpick conjecture](https://oeis.org/A194435), eight advancing tips already supply the required 16 sticks. The question is whether an older branch can add another. This note labels every such branch by where it leaves one of those eight paths. It gives a written geometric reduction to two finite experiments for each power of two. The duration bound for arbitrarily large experiments is open.

## A clock for each pair of branches

In the sector east of the diagonal and north of the horizontal axis, the advancing path reaches (2a,a) pointing east at stage 2a and (2a+1,a+1) pointing northeast at stage 2a+1. The unique fastest path to each of these vertices guarantees both turns. For each a ≥ 1, label the following two families.

* The **axial family** starts with the southeast stick out of (2a,a) at stage 2a+1.
* The **sloping family** starts with the north stick out of (2a+1,a+1) at stage 2a+2.

A family includes the descendants of its first stick. A meeting that prevents further branching ends that line of descent. If two proposers lay the same physical stick from opposite ends, it belongs to both families, and neither already occupied endpoint starts a new tip. Every stick in this sector after the initial fork is on the advancing path or descends from one of these first deviations. The original seed has eight symmetric paths after stage 2, and the mirrors absorb later arrivals as in [the sector argument](COLLISIONS.md).

Let s be the largest power of two dividing a, with s=1 for odd a. Count the age of a family starting at 1 for its first stick. The proposed last age is **2s−1** for both families. For successive pair numbers a=1 through 8 the proposed ages are 1, 3, 1, 7, 1, 3, 1, 15.

## Why this would give 16

If both families have lost all their growing tips by age 2s−1, their last possible sticks are at stages 2(a+s)−1 and 2(a+s). Fix a target stage 2B+1 with B a power of two. For each earlier pair 1 ≤ a < B, the next multiple of 2s after a is a+s. Since B itself is a multiple of 2s, a+s ≤ B. Those earlier pairs are finished by stage 2B. The new fork at 2B+1 supplies two sticks on each of the eight paths. This proves the conjecture **if** the lifetime bound holds at every size.

## Two experiments that apply at any launch time

The odd binomial coefficients in row a enumerate the axial and sloping frontier tips, with indices r starting at the corner. The first two marked indices are 0 and s, and the next possible mark lies at or beyond 2s. In row a−1 the indices 0 through s−1 are all marked. These facts follow by expanding (1+z)^a over the two-element field: each set binary digit b contributes a factor (1+z^(2^b)). See [the perimeter derivation](FENCE.md).

**Axial side.** At stage 2a the two east-pointing roots at (2a,a) and (2a,a−2s) are the only live frontier tips between those heights, inclusive. The full stretch of the preceding row has drawn an unbroken zigzag between the backs of the two spurs. Relative to (2a,a), its vertices are (−1−(y mod 2),y) for −2s ≤ y ≤ 0, where the remainder is 0 or 1. Add the unit east spur at either end. This entire initial configuration depends only on s.

**Sloping side.** Start one stage later and translate (2a+1,a+1) to the origin. The two northeast-pointing roots are now (0,0) and (−s,s). Write P_r=(−1−r,−1+r). The old staircase joins P_r to P_(r+1) through (−2−r,−1+r), for 0 ≤ r < s. Add the two northeast spurs from P_0 and P_s to the roots. Here, too, the configuration depends only on s.

**Isolation through age 2s−1.** At the initial time these bases have sealed every internal vertex. On the axial side, the base lies between columns 2a−2 and 2a−1. Through stage 2a−2 no stick could go beyond the first column. Only the listed extreme diagonals can reach the second column at the following stage. Its inner endpoints are sealed. The two end tips send their other cardinal sticks away from the interval. A cardinal from behind the base cannot cross the zigzag. The sloping base lies between the bounds x+y=3a−1 and 3a. Only the listed extreme arrivals reach these levels at stages 2a−1 and 2a respectively. At stage 2a+1 the inner staircase vertices have already fired or received a double arrival. The two other diagonals from its end tips point away from the interval. Thus the exterior between the spurs starts empty, and no old active vertex on the base can seed it.

Follow the two diverging paths from the roots along the fastest advancing front. On the axial side they alternate an outward diagonal and east. On the sloping side they alternate the outward cardinal (east or north) and northeast. Both stay on the extreme line at every stage. They always exist up to and including age 2s−1. Indeed, the endpoints reached by one initial frontier root form a dependency interval that expands by one index per pair of steps; at the extreme end there is a single advancing path. An outside source would need to be less than s indices away to interfere before the terminal fork. The first possible competing source is at least s indices away. At the terminal fork a meeting may seal the new endpoint, but both sticks reaching it are laid.

The old base, its spurs and the two growing paths now bound the relevant part of the pattern from behind and on both sides. A branch cannot round the growing end of a path: at every stage its endpoint is already on the fastest possible frontier. More explicitly, on an axial diagonal round both parents of proposals crossing in the outermost layer would have to be on the preceding extreme column at adjacent heights; all growing tips there have heights of one parity. On a sloping diagonal round, a diagonal transverse to a new extreme northeast edge would need a parent already beyond the preceding maximum of x+y. A cardinal edge has no transverse lattice crossing. Earlier parts of either path are occupied barriers. A tip landing on an old boundary vertex stops. A proposal that crosses a previously drawn boundary edge can have no second interior crossing with a different unit edge. Thus no external proposal can enter the enclosed region or suppress an internal stick across the boundary. Up to the terminal round the incoming direction at each moving end is known, so its inward proposals are also known.

Consequently one can start just the two roots with the indicated base and spurs, apply the ordinary rule, and trace the selected first inward stick from the origin. Every labelled stick through age 2s−1 agrees, after translation, with the original pattern at any a having this s. The selected family cannot itself be a moving end of the diverging paths: it took the other first turn, and the extreme continuation of its root is unique. Nor can it reach the far diverging end on the front, since that would require travelling farther tangentially than the extreme continuation from its own root. Thus a possible terminal coarrival from outside at a diverging end cannot change the selected family's live-tip status. When the experiment has no labelled live tip at the terminal round, that conclusion applies at all those launch times.

**The lower bound holds at every size.** Follow the two *converging* paths from the same roots. On the axial side these alternate southeast/east and northeast/east. On the sloping side they alternate north/northeast and east/northeast. Their advancing ends are the facing extremes of the two dependency intervals. With no marked index between the roots they reach each other for the first time at age 2s−1. Thus the selected family always contributes a stick at that age. The unproved direction is whether any of its other descendants outlast that meeting.

## Computation and remaining gap

[The labelled simulator](chamber.py) runs the two experiments above and requires zero labelled growing tips at the claimed last age. It also independently starts from the original four diagonals to compare every labelled stick, including its birth time, for the first 72 pairs. These checks use Python. The geometric isolation argument has not been formalized in Lean.

| Largest dividing power s | Last age in both experiments | Axial family sticks | Sloping family sticks |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 3 | 5 | 5 |
| 4 | 7 | 23 | 19 |
| 8 | 15 | 98 | 76 |
| 16 | 31 | 400 | 299 |
| 32 | 63 | 1,599 | 1,191 |
| 64 | 127 | 6,387 | 4,777 |
| 128 | 255 | 25,507 | 19,092 |
| 256 | 511 | 101,961 | 76,424 |

Together with isolation, this covers every pair number a that is not divisible by 512, including arbitrarily late pairs. The exceptions include every sufficiently large power of two. Their density says nothing about the probability of the original conjecture. A proof must bound the lifetimes in both experiments for unbounded s.

Run `python3 chamber.py --compare 72 --max-size 256` from this directory. Omar E. Pol proposed the [original conjecture](https://oeis.org/A194435). Research by Codex for @garrytaulu.
