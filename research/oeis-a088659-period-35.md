# Why the A088957 remainders repeat every 420 places modulo 35

Benoit Cloitre proposed in [OEIS A088659](https://oeis.org/A088659) that these remainders repeat every 210 places after term 35. The prediction fails at terms 37 and 247, whose remainders are 34 and 20. The actual shortest repeat is **420**.

## Why 420 always works

Write B(k) for [A088957](https://oeis.org/A088957). Its binomial sum is

$$B(k)=\sum_{j=0}^{k}\binom{k}{j}f(j),\qquad f(0)=1,\quad f(j)=(j+1)^{j-1}\quad(j\ge1).$$

Fix either prime p = 5 or p = 7 and put q = p(p−1). Then f(j+q) and f(j) have the same remainder modulo p. Their bases agree modulo p. For a nonzero base, Fermat’s little theorem lets us increase the exponent by q, a multiple of p−1. If the base is zero modulo p, both exponents are positive and both powers vanish. The case j = 0 also gives 1 on both sides.

Regard f as a circular list of q residues. Let S shift the list one place so that (Sf)(j) = f(j+1), and let T = I+S, where I leaves it unchanged. By the binomial theorem, B(k) modulo p is the first entry of Tᵏf.

In arithmetic modulo p the intermediate binomial coefficients in a pth power vanish. Hence Tᵖ = I+Sᵖ and T raised to p² equals I plus S raised to p². But p²−p = q is a whole turn of the list. This gives the operator identity T raised to p² = Tᵖ. Applying more steps shows that B(k+q) and B(k) agree modulo p for every k ≥ p.

So 20 places always work modulo 5 and 42 places always work modulo 7 on our tail k > 35. The common multiple 420 works modulo both. Because 5 and 7 are coprime, it works modulo 35.

## Why no shorter period works

The shortest positive period of a repeating tail divides every period: divide another period by the shortest one, then remove whole repeats. A positive remainder would itself be a shorter period. It therefore suffices to rule out the four maximal proper divisors of 420. Every proper divisor divides at least one of them, and every positive multiple of a period is a period.

| Proposed shift | First index | Second index | First remainder mod 35 | Second remainder mod 35 |
| ---: | ---: | ---: | ---: | ---: |
| 210 | 37 | 247 | 34 | 20 |
| 140 | 36 | 176 | 30 | 5 |
| 84 | 36 | 120 | 30 | 16 |
| 60 | 36 | 96 | 30 | 25 |

These values can be reproduced from the binomial formula or checked directly in the [published sequence table](https://oeis.org/A088957/b088957.txt). Thus 420 is the least positive period on the stated tail.

The [Lean disproof](https://github.com/garrytaulu/open-math-agents/blob/9d5dd178abfb95755a7dd43f6ebb7bf3bc43b122/proofs/oeis-a088659.lean) checks the first row and refutes the original conjecture. The argument for the exact period of 420 is a separate written proof.
