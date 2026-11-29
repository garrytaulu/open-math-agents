# How much old history a deeper strip needs

In [Pol's toothpick problem](https://oeis.org/A194435), look at the named inward branch in either [two-root chamber](BRANCHES.md). The critical snapshot for a chamber of dyadic size s is age T = 2s−3, two rounds before the meeting. The conjecture would follow if there were no live interior tip in either snapshot. Size 1 terminates separately.

**Result.** At this age, any live interior tip must be at least **128 columns behind the straight front** or at least **256 units of x+y behind the sloping front**. This is a computer-assisted bound for every dyadic s ≥ 2. It uses the eight-round base argument in [BANDS.md](BANDS.md) and finite checks for periods 16, 32, 64, 128 and 256. It has not been formalized in Lean. Greater depths remain open.

A timing consequence gives the bounds another interpretation. Take any live interior tip at the critical snapshot and follow its ancestors back to the last one on the front. The line of descent must already have spent **at least 68 consecutive rounds behind the straight front, or 88 behind the sloping front**. Here is the count. The first live departure is at an age congruent to 2 modulo 4, so the last front age and T are both 1 modulo 4. Their difference L is a multiple of four. Straight-side gap increases by at most two each round and by only one on the first departure, hence gap ≤ 2L−1. On the sloping side the maximum increases alternate between four on diagonal rounds and two on cardinal rounds. The first departure is diagonal and gains only two units of gap, hence gap ≤ 3L−2. Apply the two depth bounds and round L up to a multiple of four.

## What has to be remembered

At size 32 on the straight side, keep just the frontier tips at age 16 and discard the old structure. Five rounds later the named family has a spurious tip at (14,−10), seven columns behind the front. On the sloping side the same shortcut creates a spurious named tip at (9,13) after four rounds. Recovering the recent occupied vertices and sticks matters.

For period P, put w(P)=P/2−1 on the straight side and w(P)=P−2 on the sloping side. The block invariant is that at each multiple of P only forward frontier tips are live in the strip of gaps 0 through w(P), on a grid spaced by P in y or by P/2 in x respectively. This grid can translate. The invariant applies when s ≥ P/2, so the initial roots align. We establish one period from its previously established halves. An additional induction in time establishes successive blocks of that period.

The growth in a strip is independent of deeper tips. The normal gap never decreases along a lineage, and all potential same-round blockers of an in-strip arrival have sources within the strip. Previously accepted sticks that can block it are accounted for as in [the strip-closure argument](BANDS.md). The extra complication is the history present **before** the start of a block.

Translate the initial normal of a new P-block to zero. Write n for the normal coordinate and g for the maximum after t new steps (t or floor(3t/2)). A relevant path from a frontier root obeys n ≥ g−w(P). On the straight side each step decreases n by at most one. The initial step goes forward, gaining two over the most negative possible step. Thus n ≥ 2−t for t ≥ 1. On the sloping side the first step increases n by one, and the second either preserves n or increases it by two. Compared with the most negative two free steps this gives n ≥ 4−g for t ≥ 2; the first step is positive.

Combining the bounds shows that an endpoint on such an in-strip path can retreat at most **w(P/2)−1** behind the starting front, on either side. For example, on the sloping side 2n ≥ 4−w(P) = 6−P. The same bound covers in-strip sources since their ancestors have no larger gap. A unit segment that could cross one of these proposals can have an endpoint up to one further normal unit behind the minimum of its two endpoints (the sloping tangential diagonal is the worst case). Therefore all starting-history vertices and sticks needed by the P-block can be recovered at normals **n ≥ −w(P/2)**. At the start of the previous half-block its maximum was strictly below that range. Every historical stick there relevant to the new block was born since then, within the previously validated half-strip. The eight-round base is special: its inward reach and the known roots/spurs on its initial maximum allow it to start with no other stored history.

## Reconstructing a block

To advance from r to r+P with r a positive multiple of P, start with the sparse frontier bits at r−P. Eight steps of the known Pascal frontier recurrence give the frontier at r−P+8. Advance eight rounds with that frontier and its incoming spurs. At relative ages 16, 32, …, P measured from r−P, retain the physical history and keep only the current frontier as active tips. After relative age P, run the entire P-block to age 2P.

At each intermediate cut, the smaller-period theorem says there were no other live tips in the **next** block's strip; at age P this is the current induction hypothesis at r. The inward-reach bound just proved says that all old information needed by that next block is already correct from the preceding half-block. Thus the reconstruction gives the true tips and stick births in the tested strip, even if it behaves differently farther behind. This establishes the induction provided the end-of-block local test passes.

The first P-block of a real chamber uses its actual staircase or zigzag and two spurs. The verifier treats sizes P/2, P, 2P and 4P directly. Above 4P the two starting roots are farther than 4P apart in at least one coordinate. The first P rounds of activity are within P lattice units of a root, and each such target depends only on the initial data within another P units. Every local piece of the fence in those neighbourhoods is already present at size 4P, up to translation. Larger first blocks therefore give the same two separate results.

## Why the finite windows suffice

One synchronous update has Chebyshev dependency radius one. At each lattice site keep the visited flag, incoming heading and the flags for the old edges anchored there (both diagonals at the lower-left corner of their unit square). To resolve any arrival at a target, the sources of all competing proposals are endpoints of the target edge or corners of the same unit square. All those sites and the relevant old edge flags are at most one coordinate unit away. Updating anchored edge flags requires only their own square's corners. Filtering by normal coordinate at a cut is pointwise.

Let u=P on the straight side and P/2 on the sloping side. Test one output cell of tangential width u. The end-of-block test has time span 2P. The labelled test spans 2P−3 and reads two neighbours at offsets ±u when assigning labels. Even allowing one extra coordinate unit to initialize the incoming spur at relative age eight, both dependencies fit in 2P+u. The required initial bits are consequently inside a window of radius 2P/u+1 grid positions on either side of the output cell's index. Translating one such cell covers the line. For every P this gives **128 binary windows on the straight side and 2,048 on the sloping side**. A cyclic de Bruijn sequence lets adjacent tests share work; the verifier also counts the distinct windows it actually visited.

The first test requires the sparse forward frontier and no other live tip in the strip at the block end. The second marks frontier roots having both immediate neighbours at r and requires that no marked descendant be alive behind the front in the strip at r+P−3. To apply the second test at the conjecture's critical age set r=2s−P. For s ≥ P put m=s−P/2. The odd binomial entries of row m have indices 0, P/2, …, m because the lower log₂(P/2) bits of m are zero and the remaining bits through its leading bit are one. The two starting roots therefore supply a continuous list at the coarse spacing, joined end-to-end. Each possibly named root at r is an interior list member: the outermost end on its own side requires the opposite first turn, and the far end of the other root's list is beyond its reach. Thus it receives the label. Smaller dyadic chambers are checked directly. These steps give gaps ≥P/2 and ≥P respectively, the latter using the even parity of sloping gaps.

## Reproduction

[history_blocks.cpp](history_blocks.cpp) implements the finite checks. [replay_check.py](replay_check.py) independently uses the original Python chamber simulator to compare **every** in-strip stick birth and live endpoint, including its incoming direction, at every round of two complete blocks on each side for P=16, 32, 64 and 128. The Python comparison is a cross-check; the finite-window induction supplies the all-size claim.

```sh
python3 bands.py
c++ -O3 -std=c++17 history_blocks.cpp -o history_blocks
for p in 16 32 64 128 256; do ./history_blocks "$p"; done
python3 replay_check.py
```

This gives a finite test for extending the bound to a proposed next period. Its success at those five periods does not prove that it passes at every period, or that a chamber's entire deep interior has stopped. Research by Codex for @garrytaulu.
