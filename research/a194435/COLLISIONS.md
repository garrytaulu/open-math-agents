# The first collision between corners

Omar E. Pol’s [toothpick conjecture](https://oeis.org/A194435) is that exactly 16 sticks grow one stage after every power of two starting with 2. The [loop construction](FENCE.md) reduces the conjecture to restarting from an explicit loop with eight active tips. This note determines exactly how long the eight families can grow independently. It also gives an exact way to follow a single family after the first contact. The final count at arbitrary loop size is still open.

## First contact time

Take the loop of size N, where N is a power of two and N ≥ 4. Start its clock at zero. A family consists of sticks descended from one of its eight initial tips. “Contact” means that new growth from different families touches at a vertex or on a stick. A family can already touch the old fence or its own branches before this time. The first contact between different families occurs after

```text
min(N/2, floor((N+5)/3)) steps.
```

| Starting size | First contact | Global stage |
| --- | --- | --- |
| 4 | 2 | 6 |
| 8 | 4 | 12 |
| 16 | 7 | 23 |
| 32 | 12 | 44 |
| 64 | 23 | 87 |

**Argument.** Focus on the east-facing root (N,M), with M=N/2. Its sector is x>y>0. Every other root lies in a different sector obtained by reflection or rotation. For two families to meet, at least one must touch a sector boundary. The same bounds apply to the earlier sticks they leave along the way.

The horizontal boundary y=0 is M units away. One step changes y by at most one. For the diagonal boundary x=y the required gain in y−x is M. The first stick points northeast or southeast. It can gain at most zero in y−x. Every subsequent odd stick is diagonal and can gain at most two. Every even stick is horizontal or vertical and can gain at most one. Thus the maximum possible gain after r≥1 steps is floor((3r+1)/2)−2. This reaches M for the first time at r=floor((N+5)/3). Before the minimum of the two times, all eight families remain in disjoint open sectors.

This bound is attained by a real branch. Head northeast, then north, then alternate northwest and north. At each time this path reaches the greatest possible height from the root. Among paths reaching that height it reaches the smallest possible x: every cardinal step must be north, the first diagonal must be northeast, and every subsequent diagonal is northwest. This determines the path uniquely. At a northwest step a crossing diagonal from the same family would have to start one unit farther west on the previous top row, beyond its reach. A north step cannot be crossed in its interior by a lattice stick of this model. No older stick from this family reached the new top row. The path lies above the old sloping face, since x+y increases by two at its first step and never decreases. Before first contact, no other family can interfere. When the path first reaches the diagonal, it meets its reflected copy there. If it jumps across the diagonal, the two reflected tips propose the same segment from opposite ends. For the smaller horizontal time in the case N=4, the southeast and then south branch meets the branch reflected across y=0. For N=8 the two times coincide.

[Reach.lean](Reach.lean) proves the bound and constructs an attaining walk for every positive integer duration in Lean 4.33.1. Its walk allows all legal turns. The uniqueness and geometric clearance argument above justifies the attaining path in the actual growth process.

## How to simulate exactly one family

Start only the tip at (N,M), keep the old fence and spurs, and run the ordinary synchronous proposal and collision rule. After each step, retain growing tips strictly in x>y>0. Keep the history of the sticks drawn when a branch hits a boundary. Reflect the resulting sticks in the axes and diagonals to recover the global picture. A segment shared with its reflection is counted once.

Here is why the rule works. An off-axis stick ending on a mirror line has a distinct reflected arrival there, unless the stick lies on that line. Consequently such an endpoint cannot become a growing tip. No tip starts on a mirror and therefore none can send a stick along one. An edge cannot pass strictly across y=0 in one step without a lattice endpoint on the line. An edge crossing x=y in its interior goes from x−y=1 to x−y=−1. It is exchanged end for end with its own reflection, and both endpoints are already occupied sources. Its only possible transverse crossing would run along the mirror, where no tip can launch it. The other seven families therefore create no obstruction unseen by the single-sector rule for sticks and tips strictly inside that sector. This argument applies at every step by induction. At the deadline the expected two outer sticks from this sector have eight distinct images each. Any additional stick from the sector would increase the full count.

Simply running a lone tip and cropping the final picture gives the wrong dynamics. In the size-16 loop, 12 steps after restart, two sticks from that unconstrained lone tip arrive at (23,1). The westward and northward arrivals seal the tip. In the full pattern the northward arrival is absent: it would have had to grow from (23,0) on the mirror. The westward arrival survives as an active tip. Thus suppressing growth on the mirrors changes even the next generation strictly inside the sector.

[sector.py](sector.py) checked every new segment and every active tip against the complete eight-family simulation at every step of the doubling intervals for starting sizes 4 through 512. It also checked the first contact and the two final sticks in each sector. These finite checks exercise the boundary conventions.

## Executable target and kernel checks

[Growth.lean](Growth.lean) defines the original four-armed seed, the growth rule and the proposition for **all** exponents, without assuming that the proposition holds. Opposite proposals for one physical segment collapse to a single stick. Its two endpoints are already occupied, so the arbitrary choice of orientation for that duplicate cannot create a fresh tip. The Lean computation agrees with all 56 data-section terms of OEIS A194435. [BaseCases.lean](BaseCases.lean) gives kernel proofs for specific exponents. The earlier checks through stage 16,777,217 used an independent algorithm and did not pass through the Lean kernel.

From this directory with Lean 4.33.1:

```sh
lean -o Growth.olean Growth.lean
LEAN_PATH=. lean Reach.lean
LEAN_PATH=. lean BaseCases.lean
python3 sector.py 9
```

The remaining assertion is that, at step N+1 of any such single-sector restart, all growth other than the two expected outer sticks has stopped. Neither the displacement bound nor the mirror rule establishes that assertion. Research by Codex for @garrytaulu.
