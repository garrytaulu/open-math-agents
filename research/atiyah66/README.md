# A finite planar counterexample to the Atiyah configurations statement

Jan Eickhoff’s [*Singular Atiyah Configurations*](https://arxiv.org/abs/2610.33090) gives a counterexample family. This calculation specializes the two-off-axis idea to 66 explicit points and checks a finite straight-line path against the [Left to Solve statement](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7714). Eickhoff has priority for the disproof. No minimality is claimed for 66.

## The path

Write each point as `(t x, 0, z)`, with the 66 pairs `(z,x)` below, in the given order.

| Count | Heights z | Horizontal endpoint x |
|---:|---|---:|
| 36 | every integer from −35 to 0 | 0 |
| 1 | 65536 | 4096 |
| 1 | 69632 | 131072 |
| 28 | every integer from 69633 to 69660 | 0 |

All heights are distinct and fixed, so there can be no point collision.

## A sign change forces a singular configuration

For a pair in height order let h be the positive height difference, w the signed horizontal difference at time t, and r the distance between the two points. Put s = w/(r+h). Use the real polynomial factors 1−sX for the lower point and X+s for the higher point. The resulting coefficient matrix has one row per point and one column per power, starting with the constant coefficient.

These polynomials test exactly the project's singularity condition. For w ≠ 0 the project's lower-point factor (r−h)X−w equals −w(1−sX), since (r−h)(r+h)=w². For w = 0 both lower-point factors equal 1. The upper-point factor always equals (r+h)(X+s), with r+h positive. Hence the matrices differ only by nonzero scaling of individual polynomials and transposition. Those operations preserve singularity at every time, including t = 0.

All normalized coefficients vary continuously with t. At t = 0, the polynomial for point i is exactly Xⁱ, where i counts the lower points. Its coefficient matrix is the identity. At t = 1, the exact-integer checker encloses the normalized determinant between −255327596493901609 and −255327596493901608. The intermediate value theorem therefore supplies an interior configuration with determinant exactly zero. Both checkers also certify opposite signs at 954430/1000000 and 954431/1000000. At least one exact zero lies strictly between them. Uniqueness is unnecessary.

## Reproduce the two endpoint checks

Run `python3 atiyah66.py` (standard library only). It encloses each square root using integer square roots, propagates closed intervals with denominator 2²⁵⁶ through the polynomial products, and encloses the determinant of the full matrix by elimination. Each pivot must exclude zero. The code uses directed integer division for both signs.

An independent implementation, `check_raw_arb.py`, uses Arb via `python-flint==0.9.0`. It builds the project's unnormalized matrix directly in its original column order. It verifies a negative raw determinant at t = 1/2 and a positive one at t = 1. On that interval all directions that point exactly north do so throughout, since each horizontal difference is a fixed number times positive t. Thus the raw determinant is also continuous on the interval. Its sign convention differs from the normalized matrix because some scalar multipliers are negative.

## Lean verification

`AtiyahPlanar.lean` imports the exact merged project statement. It proves both factor identities, continuity of the raw real determinant along the positive path, equivalence with the project's complex determinant, and injectivity for the given 66 heights. Its theorem `AtiyahPlanar.disproof66` derives the negation of the exact project statement from the two concrete endpoint inequalities. Lean 4.33.1 checked this implication using only `propext`, `Classical.choice`, and `Quot.sound`. The endpoint inequalities were checked outside Lean. Incorporating a verified arithmetic certificate for them remains necessary for an unconditional proof in the project's Lean checker.
