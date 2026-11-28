## Three other Rule 493 conjectures

The same diagonal bits give three further conjectures of Colin Barker from 13 June 2017. Let the digit at lattice point (j,j) have weight b^j when reading from the corner to the origin, and b^(t−j) when reading from the origin to the corner. Base 2 gives the numerical value of the binary string. Base 10 records that same string using decimal place values, as in OEIS A288661 and A288662.

Write Q(m) = (b^m−1)/(b−1). Summing the places occupied by the ON cells of the diagonal gives the following exact values in either direction. Both orientations start at 1.

| Stage | Corner to origin | Origin to corner |
| --- | --- | --- |
| 2m, m ≥ 1 | Q(m) | b^(m+1) Q(m) |
| 2m+1, m ≥ 0 | b^(m+1) Q(m+1) | Q(m+1) |

In particular, set z=x² and D=(1−z)(1−bz)(1−b²z). Summing the two geometric sequences in each parity class shows that both generating functions have denominator D. For the corner-to-origin direction, the numerator is

1 + bx − (b²+b)x² − bx³ + (b³+b)x⁴ − b³x⁶.

For the origin-to-corner direction, the numerator is

1 + x − (b+1)x² − b²x³ + (b³+b)x⁴ − b³x⁶.

Taking b=2 or b=10 gives the numerators and denominators in A288661 (corner to origin, b=10), A288662 (origin to corner, b=10), A288663 (corner to origin, b=2), and A288664 (origin to corner, b=2). Taking coefficients of degree t≥7 gives the claimed recurrences in all four entries. These corollaries follow from the same diagonal invariant.

Sources: [A288661](https://oeis.org/A288661), [A288662](https://oeis.org/A288662), [A288663](https://oeis.org/A288663), [A288664](https://oeis.org/A288664).
