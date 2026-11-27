"""Independent check of the project matrix using python-flint 0.9.0."""
from flint import arb, arb_mat, arb_poly, ctx

ctx.prec = 1024
X = arb_poly([0, 1])


def raw_det(t):
    # Coordinates (x,z) are assembled separately from the normalized checker.
    sites = [(0, j) for j in range(-35, 1)]
    sites += [(4096, 65536), (131072, 69632)]
    sites += [(0, j) for j in range(69633, 69661)]
    columns = []
    for i, (xi, zi) in enumerate(sites):
        poly = arb_poly([1])
        for j, (xj, zj) in enumerate(sites):
            if i == j:
                continue
            dz = zj - zi
            dx = t * (xj - xi)
            if xj == xi and dz > 0:
                continue  # The project's north-pole factor is exactly one.
            length = (dx * dx + dz * dz).sqrt()
            poly *= (length - dz) * X - dx
        columns.append(poly)
    return arb_mat([[p[k] for p in columns] for k in range(len(sites))]).det()


if __name__ == "__main__":
    early, late = raw_det(arb(1)/2), raw_det(arb(1))
    print("project determinant at t=1/2:", early.str(12))
    print("project determinant at t=1:  ", late.str(12))
    assert early < 0 < late

    left = raw_det(arb(954430)/1000000)
    right = raw_det(arb(954431)/1000000)
    assert left < 0 < right
    print("certified zero bracket: (954430/1000000, 954431/1000000)")
