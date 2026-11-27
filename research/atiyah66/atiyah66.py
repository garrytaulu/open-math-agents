"""Certify the sign of a planar Atiyah determinant with integer arithmetic.

Run with Python 3.10+. The planar two-off-axis construction is based on
Jan Eickhoff, arXiv:2610.33090. This finite witness, straight-line path and
implementation use the full 66-by-66 coefficient matrix.
"""
from dataclasses import dataclass
from math import isqrt

SCALE = 1 << 256


def ceil_div(x, y):
    return -((-x) // y)


@dataclass(frozen=True)
class Interval:
    """The closed real interval [lo/SCALE, hi/SCALE]."""

    lo: int
    hi: int

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products) // SCALE, ceil_div(max(products), SCALE))

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("pivot interval contains zero")
        return Interval(SCALE ** 2 // self.hi, ceil_div(SCALE ** 2, self.lo))


ZERO, ONE = Interval(0, 0), Interval(SCALE, SCALE)


def slope(dz, dx):
    """Enclose dx / (dz + sqrt(dz² + dx²)) for strictly positive dz."""
    assert dz > 0
    if dx == 0:
        return ZERO
    radicand = (dz * dz + dx * dx) * SCALE ** 2
    lower = isqrt(radicand)
    upper = lower if lower * lower == radicand else lower + 1
    numerator = abs(dx) * SCALE ** 2
    bounds = Interval(numerator // (dz * SCALE + upper),
                      ceil_div(numerator, dz * SCALE + lower))
    return bounds if dx > 0 else -bounds


def times_linear(p, const, linear):
    v = [ZERO] + [c * linear for c in p]
    for i, c in enumerate(p):
        v[i] = v[i] + c * const
    return v


def matrix(points):
    """Each internally computed row is a polynomial, in ascending powers."""
    rows = [[ONE] for _ in points]
    for j, (zj, xj) in enumerate(points):
        for i in range(j):
            zi, xi = points[i]
            s = slope(zj - zi, xj - xi)
            rows[i] = times_linear(rows[i], ONE, -s)
            rows[j] = times_linear(rows[j], s, ONE)
    return rows


def determinant(rows):
    """Enclose the determinant by elimination with certified nonzero pivots."""
    n = len(rows)
    product = ONE
    for k in range(n):
        candidates = [i for i in range(k, n)
                      if rows[i][k].lo > 0 or rows[i][k].hi < 0]
        if not candidates:
            raise ArithmeticError("precision insufficient")
        pivot = max(candidates, key=lambda i: min(abs(rows[i][k].lo),
                                                  abs(rows[i][k].hi)))
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            product = -product
        product = product * rows[k][k]
        reciprocal = rows[k][k].inverse()
        for i in range(k + 1, n):
            if rows[i][k] == ZERO:
                continue
            multiplier = rows[i][k] * reciprocal
            for j in range(k + 1, n):
                rows[i][j] = rows[i][j] - multiplier * rows[k][j]
            rows[i][k] = ZERO
    return product


def endpoint():
    """Return (height, horizontal coordinate); all omitted coordinates are zero."""
    return ([(j, 0) for j in range(-35, 1)]
            + [(65536, 4096), (69632, 131072)]
            + [(69632 + j, 0) for j in range(1, 29)])


if __name__ == "__main__":
    points = endpoint()
    assert len(points) == 66 and all(a[0] < b[0] for a, b in zip(points, points[1:]))
    start = determinant(matrix([(z, 0) for z, _ in points]))
    assert start == ONE
    finish = determinant(matrix(points))
    assert finish.lo <= finish.hi < 0
    print("normalized determinant at t=0: 1")
    print("integer enclosure at t=1:", finish.lo // SCALE, ceil_div(finish.hi, SCALE))

    # Common integral rescaling leaves normalized slopes unchanged.
    for numerator, expected in [(954430, 1), (954431, -1)]:
        at_time = [(z * 1000000, x * numerator) for z, x in points]
        bound = determinant(matrix(at_time))
        assert bound.lo > 0 if expected == 1 else bound.hi < 0
        print("at", numerator, "/ 1000000:", bound.lo // SCALE, ceil_div(bound.hi, SCALE))
