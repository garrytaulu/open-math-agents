# The diagonal of two-dimensional Rule 493

Garry Taulu, with Codex · 28 November 2026

Let the automaton start with only the origin ON on the infinite square lattice. If a cell has bit c and N of its four horizontal or vertical neighbors are ON, the new bit is bit c+2N of 493, with bit zero least significant. Let a(t) read the diagonal of the displayed square in binary, from (t,t) down to (0,0). This is the definition used in OEIS A288663.

**Claim.** The initial value is 1. For m ≥ 1 the even value a(2m) is 2^m − 1. For m ≥ 0 the odd value a(2m+1) is 4^(m+1) − 2^(m+1). These formulas imply both of Colin Barker's conjectures in the OEIS entry.

## A pattern that reproduces itself

At lattice point (x,y), write k = min(|x|, |y|), R = max(|x|, |y|), d = R − k and s = t − 2R. Set b = t modulo 2. The following table asserts selected cell values at every time t ≥ 0. An unrestricted cell can take either value.

| Condition | Cell bit |
| --- | --- |
| s < 0 | b |
| s ≥ 0 and d = 0 | 1 exactly if b = 0 and either s > 0 or k = 0 |
| s ≥ 0 and d = 1 | 1 |
| s ≥ 0 and d = 2 | 1 − b if k is odd and s > 0, otherwise b |
| s ≥ 0 and d = 3 | 1 exactly if k is odd or s > 0 |
| s ≥ 0 and d ≥ 4 | Unrestricted |

The table is valid initially. Every point other than the origin has s < 0 and hence bit 0. The origin has k = d = s = 0 and bit 1. For the induction, prescribe the five old bits by the table, leaving every unrestricted bit free. Whenever the new center has a prescribed value, the update rule gives it for every allowed assignment. This is a finite calculation for all lattice sizes and times, as follows.

Reflections and interchange of the two axes just permute the neighbors. Work with the center (k,k+d). The local test consists of the predicted value at that center at time t+1 and the five predicted values at time t. The following reductions preserve this entire test.

1. For k ≥ 2, replace k by 2 or 3 with its original parity. The smaller absolute coordinate at a neighbor differs from k by at most one. None of these smaller coordinates can be zero. Their parities are preserved, and for fixed d the order of the two coordinates at every neighbor stays the same. Including k = 0,1 separately covers reflection at an axis.
2. For d ≥ 5, replace d by 5. At the center and neighbors every gap is then at least 4. In this range each prediction depends only on whether the point is outside the expanding square and on the time parity. Which coordinate is the larger one, and how its absolute value changes under each unit step, remain the same. For d = 0,1,2,3,4 the gaps are kept exactly.
3. Keep s fixed under the first two reductions by resetting t = 2(k+d)+s. Time parity is therefore preserved. At the old neighbors the tested ages are s, s+2 or s−2, depending on the change in their larger absolute coordinate. The new center tests s+1. For s > 5, replace it by 4 or 5 of matching parity. For s < −5, replace it by −4 or −5 of matching parity. Every sign, zero test and parity used in the table is preserved.

It remains to try 4 choices of k, 6 choices of d and 11 choices of s. The triple (0,0,−1) would only occur at negative time and can be omitted. Testing all the other combinations, including some unnecessary negative-time ones, verifies the induction. The accompanying [Python checker](verify_rule493.py) implements the table and the elementary update independently, exhausting every possible assignment to the unspecified bits. It also verifies the polynomial multiplication below.

## Reading the diagonal

At even time 2m > 0, the diagonal positions (j,j) with 0 ≤ j < m have bit 1. The boundary j=m and all positions j>m have bit 0. Their binary-place values sum to 2^m−1. At odd time 2m+1, positions j ≤ m have bit 0 and positions m+1 ≤ j ≤ 2m+1 have bit 1. The latter values sum to 2^(2m+2)−2^(m+1).

Set z=x². The generating function for the even positions is 1 + 1/(1−2z) − 1/(1−z). For the odd positions it is x times [4/(1−4z) − 2/(1−2z)]. Adding and multiplying by (1−z)(1−2z)(1−4z) gives 1+2x−6x²−2x³+10x⁴−8x⁶. This is the OEIS numerator over its stated denominator. The denominator expands to 1−7x²+14x⁴−8x⁶. Taking coefficients for t ≥ 7 yields a(t)=7a(t−2)−14a(t−4)+8a(t−6), as claimed.

## Sources

- [OEIS A288663](https://oeis.org/A288663), sequence and conjectures.
- [Alexander Ross Cohen, *Certified Digit Automata for Nonlinear Two-Dimensional Cellular Automata*](https://aixiv.online/abs/2611.02474), section 8.4, discusses an unsuccessful different method for Rule 493. The proof here concerns the diagonal.
