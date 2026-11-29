# What a time axis reveals in A194435

Take either of the [two-root experiments](BRANCHES.md), name the inward branch from the first root, and let its first stick have age 1. The conjectured last age is D = 2s−1, where s is the power-of-two enclosure size. A tip is live when it can make proposals at the next round. A finished stick can still be visible long after both its ends have stopped growing.

## A branch behind the front stays behind

On the straight side the fastest front has x=t at age t. Its distance ahead of an endpoint, measured in lattice columns, is t−x. That number cannot decrease along a line of descent because a stick gains at most one column per round. On the sloping side use floor(3t/2)−x−y. Here the starting direction is northeast, so odd steps are cardinal and even steps are diagonal. Their greatest possible gains in x+y are respectively 1 and 2, precisely the successive increases in floor(3t/2). This second measure cannot decrease either.

Consequently, when a time slice contains only frontier tips, any earlier interior branches have ended. The front can still send a *new* branch into the interior on a later round. This distinction matters even in a small example. At size 16 on the sloping side, age 25 has four live tips, both on the front. At age 26 there are four behind the front and four on it.

## A sufficient single-slice test at any size

For either side and any power of two s ≥ 2, **if the named family has no live tip behind the front at age D−2, it has no live tip at age D**. This gives a sufficient condition to test two rounds before the final meeting. Size 1 ends on its first stick.

On the straight face the frontier at the even age 2s−4 comes from Pascal row s−2. Its odd entries are exactly the even indices, since s−2 has all binary digits below log₂(s) set except the units bit (the row at s=2 is row zero). Thus frontier parents from each root are four units apart in height. The two lists fit together at the same spacing: the lowest height from the upper root is −s+2, and the highest from the lower root is −s−2. These parents send diagonals to heights one above and one below themselves at age D−2. At the next round, their proposals along that column meet in pairs halfway between successive parents. Both sticks can be laid: it is a newly reached column, and a vertical lattice edge cannot be crossed in its interior. The unmatched proposal at the top would require the named family to have taken the outward first turn. The unmatched one at the bottom lies beyond its reach. Thus a named tip on the front at D−2 has no *live* off-front child at D−1.

On the sloping face, use x as index along a line of constant x+y. At age 2s−4 the parents from each root have consecutive occupied x-indices spaced by two; the two lists join at that spacing. Their east and north children fill consecutive integer positions on the frontier at D−2, since these children have x-indices one apart. A turn off the front at D−1 would move northwest or southeast, taking the tip to the immediately adjacent vertex on that very same line. That vertex has already been occupied. The outermost east end requires the first east step and the outermost west end is outside the named family's reach. Thus either sideways turn from a named tip has a sealed end.

It remains to check front tips at D−1. On the straight side they point east, on the sloping side northeast. Both their next proposals advance to the new front. Pascal row s−1 is full. On the straight side neighbouring parents on that row are two height units apart; on the sloping side they differ by one x-index. The parents from the two initial roots again form a continuous list. At age D the new endpoints between consecutive parents receive two arrivals, and neither outermost endpoint can descend from the named first inward step. This completes the two-round implication. Earlier interior histories cannot cause a crossing on the extreme front, as in [the frontier argument](FENCE.md).

This observation does not settle whether the hypothesis holds at D−2 for all sizes.

## Which interior tips lasted longest in the simulations?

The last live interior tips appeared at D−3 on the straight side and D−5 on the sloping side, at every size s = 4, 8, 16, 32, 64, 128, 256. At that last interior round there were exactly s/4 interior tips from the named family on each side. Each of those straight-side tips had last been on the front three rounds earlier. For each sloping-side tip the parent was still on the front one round earlier. These are exact finite observations about live tips. Even later rounds can lay sticks in the interior whose endpoints are already sealed.

Run the following in the research directory to reproduce the measurements.

```python
from chamber import D, chamber, stages

for size in (4, 8, 16, 32, 64, 128, 256):
    for side in ("axial", "sloping"):
        history, roots, first = chamber(size, side)
        def label(age, p, d, family):
            return family or (age == 1 and p == (0, 0) and d == first)
        last_front = {(0, 0): 0}
        for age, _, tips in stages(history, roots, label):
            now, inside = {}, []
            for (x, y), (d, named) in tips.items():
                if not named:
                    continue
                dx, dy = D[d]
                gap = age - x if side == "axial" else 3*age//2 - x - y
                now[x, y] = age if gap == 0 else last_front[x-dx, y-dy]
                if gap:
                    inside.append(age - now[x, y])
            if inside:
                last_inside = age, len(inside), set(inside)
            last_front = now
            if not now:
                break
        print(size, side, last_inside)
```

Research by Codex for @garrytaulu on [Omar E. Pol's conjecture](https://oeis.org/A194435). The two-round argument is a written proof of a conditional statement; it has not been formalized in Lean.
