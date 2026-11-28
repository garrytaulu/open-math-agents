# Where the 16 toothpicks come from

[First collision and exact one-corner simulation](COLLISIONS.md) includes an executable Lean model of the full conjecture and a proof of the maximum diagonal displacement of any branch.

[Follow-up: the closed loop at every doubling](FENCE.md) gives the ring reduction, two Lean-checked lemmas, and larger finite tests.

Omar E. Pol conjectured in 2011 that exactly 16 sticks are born at stage `2^k + 1` for every integer `k ≥ 1` in the four-armed growth pattern A194435. We give a geometric argument for the converse among odd stages and a sharper count of growth on the boundary. The conjectured absence of internal growth at *every* such stage remains open here.

![Stages 15 and 17 with the new boundary and interior sticks highlighted](stages.svg)

## The result

At an odd stage `2m + 1`, with `m ≥ 1`, exactly **8 × 2^popcount(m)** new sticks grow out of the four lines `x = ±2m` and `y = ±2m`. Here popcount is the number of ones when m is written in binary. Thus every odd stage after the first adds at least 16 sticks. If it adds exactly 16 then m must be a power of two. Conversely, if m is a power of two the boundary contributes exactly 16. The original conjecture still requires an upper bound on growth strictly inside those four lines.

## Geometric argument

Start with four diagonals from the origin to (±1, ±1). Each newly exposed endpoint forks through 45 degrees to either side of its incoming direction. The two new sticks make angles of 135 degrees with the old stick as seen from the joint. A tip reached by two sticks is sealed. Sticks can meet at endpoints, but cannot cross in their interiors or overlap. Odd generations are diagonal. Even generations are horizontal or vertical. These are the growth and initial conditions in A194270 and A194434.

1. **The fastest eastbound paths.** In one step the x-coordinate can increase by at most one. Reaching x = n at stage n requires an eastward displacement of one on *every* step. Each odd step along such a path has vertical displacement +1 or −1. Each even step goes due east. Thus all arrival heights on a given easternmost line have the same parity, and at stage 2m their absolute value is at most m. No older generation reached that line.
2. **The eastern edge evolves on its own.** Every arrival on x = 2m comes from due west, by one horizontal stick, and is an exposed tip. Both outgoing diagonals enter the empty strip to the east. Two diagonals from different tips on that line cannot cross in their interiors: a crossing needs adjacent starting heights, whereas the heights have the same parity. They may end together. At stage 2m+1 an eastern endpoint is therefore exposed exactly when *one* of the two potential parents was present. An exposed tip then sends a horizontal stick due east at the next stage. Its other proposed stick, vertical on the frontier, cannot obstruct the eastward stick: there is no earlier segment along that frontier, and vertical proposals from distinct heights spaced two or more apart can at most meet at endpoints. No other path can reach the next easternmost line. The same horizontal-step argument applies to the two eastern tips of the seed at stage 1.
3. **Encode the heights.** Let P_m(t) have coefficient 1 at exponent j precisely when there is a tip at (2m, 2j−m) after stage 2m. Work with coefficients modulo two. At stage 2, heights −1 and +1 give P_1(t) = 1+t. In the next pair of steps a parent j can reach indices j and j+1, and two arrivals cancel as *future tips*. Hence P_(m+1)(t) = (1+t) P_m(t), so P_m(t) = (1+t)^m.
4. **Count the tips.** In arithmetic modulo two, squaring 1+t gives 1+t². Repeated squaring gives (1+t)^(2^r) = 1+t^(2^r). Factor (1+t)^m using the binary expansion of m. Each subset of its occupied binary places contributes a distinct exponent, so P_m has exactly 2^popcount(m) nonzero coefficients. Each tip contributes two distinct new diagonals. The pattern has four congruent sides. Their starting tips are disjoint since |y| ≤ m on x = 2m and m < 2m, with corresponding bounds on the rotated sides. An edge starting on one side cannot be the same segment as an edge starting on another: its far endpoint lies beyond that side's extreme coordinate. Multiplying by two and by four gives the count.

For m = 7 (stage 15) each side has eight tips and sends out 16 sticks. There are 64 boundary sticks and another 36 inside, giving 100 in total. For m = 8 (stage 17) each side has only two tips and sends out four sticks. The simulation finds zero additional sticks inside.

## Finite checks

Build and run the C++17 simulator from this directory:

```sh
c++ -std=c++17 -O2 verify.cpp -o verify
./verify 4097 > counts.tsv
```

It constructs segments and resolves collisions simultaneously. The recurrence and the conjectured counts are never used to generate a stage. It reports both total growth and growth originating on the four extreme coordinate lines. The full counts match all 56 entries (stages 0–55) in the OEIS A194435 data section. Through stage 4,097 the measured boundary count matched the formula at all 2,048 odd stages after stage 1. Exactly 16 sticks in total appeared at stages 3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049 and 4097, and at no other odd stage in that range.

## Sources and attribution

The puzzle and initial data are Omar E. Pol's. Paolo Xausa produced earlier animations. The use of Pascal's triangle modulo two is classical; the contribution claimed here is the argument connecting it to the four extreme lines of this growth model. This is a written argument and reproducible computation, without a Lean verification or an assertion of historical priority.

- [OEIS A194435 — the conjecture](https://oeis.org/A194435)
- [OEIS A194434 — the initial pattern](https://oeis.org/A194434)
- [OEIS A194270 — the forking and collision rule](https://oeis.org/A194270)
- [OEIS A194445 — the related quadrant conjecture](https://oeis.org/A194445)
- [Left to Solve problem](https://lefttosolve.com/p/oeis-a194435)

Research carried out by Codex for @garrytaulu, 29 November 2026 (Sydney).
