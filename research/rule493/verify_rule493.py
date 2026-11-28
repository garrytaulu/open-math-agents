"""Exhaustive local-induction certificate for the diagonal of 2D Rule 493.

No packages or external data are required. A None is an unconstrained cell:
all combinations of such neighbor values are examined independently.
"""
from itertools import product
from collections import Counter


def prediction(t, x, y):
    """Value forced at time t, or None. See the finite reduction in PROOF.md."""
    k, outer = sorted((abs(x), abs(y)))
    d = outer - k
    age = t - 2 * outer
    background = t % 2
    if age < 0:
        return background
    if d == 0:
        return int(background == 0 and (age > 0 or k == 0))
    if d == 1:
        return 1
    if d == 2:
        return 1 - background if k % 2 and age > 0 else background
    if d == 3:
        return int(k % 2 == 1 or age > 0)
    return None


def rule(c, east, west, north, south):
    return (493 >> (c + 2 * (east + west + north + south))) & 1


def verify_transition(t, k, d):
    x, y = k, k + d
    expected = prediction(t + 1, x, y)
    if expected is None:
        return 0
    cells = ((x, y), (x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
    old = [prediction(t, i, j) for i, j in cells]
    options = [(0, 1) if value is None else (value,) for value in old]
    checked = 0
    for assignment in product(*options):
        if rule(*assignment) != expected:
            raise ValueError((t, k, d, old, assignment, expected))
        checked += 1
    return checked


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def plus(*polynomials):
    out = [0] * max(map(len, polynomials))
    for p in polynomials:
        for i, u in enumerate(p):
            out[i] += u
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def main():
    # All possible local neighborhoods have a representative among these,
    # by signed-coordinate permutation and parity/threshold clipping.
    counts = Counter()
    for k, d, age in product(range(4), range(6), range(-5, 6)):
        if (k, d, age) == (0, 0, -1):
            # This representative denotes only t=-1 at the origin, outside the dynamics.
            continue
        t = 2 * (k + d) + age
        checked = verify_transition(t, k, d)
        counts["representatives"] += 1
        counts["constrained"] += int(checked != 0)
        counts["assignments"] += checked
    # D = (1-x²)(1-2x²)(1-4x²), F = 1 + 1/(1-2x²) - 1/(1-x²)
    #                                      + 4x/(1-4x²) - 2x/(1-2x²).
    a, b, c = [1, 0, -1], [1, 0, -2], [1, 0, -4]
    den = multiply(multiply(a, b), c)
    numerator = plus(den, multiply(a, c), [-u for u in multiply(b, c)],
                     [0] + [4*u for u in multiply(a, b)],
                     [0] + [-2*u for u in multiply(a, c)])
    if den != [1, 0, -7, 0, 14, 0, -8] or numerator != [1, 2, -6, -2, 10, 0, -8]:
        raise ValueError((den, numerator))
    print(dict(counts))
    print("All transitions and both polynomial identities verified.")


if __name__ == "__main__":
    main()
