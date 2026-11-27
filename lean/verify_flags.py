"""Check the rank-five flag calculation with Python 3.9+ (standard library).

Run: python3 verify_flags.py

Each flag is enumerated by its entire sequence of geometric dimensions.
Forward differences certify the polynomial degrees and the signs for every
integer q >= 16. The upper degree bounds used for interpolation follow from
the dimension of the full geometric flag variety, as explained in main().
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod


def coefficients(q):
    """Evaluate the three polynomials at q using integer operations."""
    @lru_cache(None)
    def gaussian(dimension, chosen):
        if chosen < 0 or chosen > dimension:
            return 0
        if chosen == 0 or chosen == dimension:
            return 1
        return (gaussian(dimension - 1, chosen - 1)
                + q**chosen * gaussian(dimension - 1, chosen))

    @lru_cache(None)
    def product_flags(dimension, points, ranks):
        total = 0
        for geom in combinations_with_replacement(range(dimension + 1), len(ranks)):
            free = tuple(s - i for s, i in zip(ranks, geom))
            if any(j < 0 or j > points for j in free) or free != tuple(sorted(free)):
                continue
            geom_steps = zip(geom, geom[1:] + (dimension,))
            free_steps = zip(free, free[1:] + (points,))
            total += (prod(gaussian(v, u) for u, v in geom_steps)
                      * prod(comb(v, u) for u, v in free_steps))
        return total

    points = q**4
    blocks = q**16
    hyperplanes = {
        (4, 0): gaussian(8, 4) - blocks,
        (4, 1): blocks,
        (3, 1): points * gaussian(8, 3) - blocks * gaussian(4, 3),
    }
    for k in (2, 3, 4):
        hyperplanes[4-k, k] = gaussian(8, 4-k) * comb(points, k)

    @lru_cache(None)
    def f(*ranks):
        if 4 not in ranks:
            return product_flags(8, points, ranks)
        return sum(count * product_flags(d, t, ranks[:-1])
                   for (d, t), count in hyperplanes.items())

    proper = (1, 2, 3, 4)
    a = sum((-1)**k * sum(f(*ranks) for ranks in combinations(proper, k))
            for k in range(5))
    b = (-f(1) + f(1, 2) - f(1, 2, 3) + f(1, 3)
         + f(2, 3, 4) - f(2, 4) - f(3, 4) + f(4))
    c = f(1, 2) - f(1, 4) - f(2) - f(2, 3) + f(2, 4) + f(3)
    return a, b, c


def newton_coefficients(values):
    """Coefficients in the basis binomial(q - first_q, j), omitting tail zeros."""
    row = list(values)
    newton = []
    while row:
        newton.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    while newton and newton[-1] == 0:
        newton.pop()
    return newton


def ordinary_coefficients(newton, first_q):
    """Coefficients in ascending monomial order, by Newton interpolation."""
    result = [Fraction(0)] * len(newton)
    basis = [Fraction(1)]
    for j, multiplier in enumerate(newton):
        for i, term in enumerate(basis):
            result[i] += multiplier * term
        # binom(q-first_q,j+1) = binom(q-first_q,j) * (q-first_q-j)/(j+1).
        next_basis = [Fraction(0)] * (len(basis) + 1)
        for i, term in enumerate(basis):
            next_basis[i] -= term * (first_q + j) / (j+1)
            next_basis[i+1] += term / (j+1)
        basis = next_basis
    return result


def main():
    # For a subspace flag, sum u(v-u) over its steps. Refining a step
    # u->v into u->k->v increases this sum by (k-u)(v-k). Thus its
    # Gaussian-binomial product has degree at most d(d-1)/2.
    # In dimension 8 this is 28; the top binomial(q^4,k) adds at most 16.
    # In each hyperplane d<=4, so the geometric product has degree <=6.
    # Its hyperplane multiplicity has degree at most 20 (inspect six types).
    # Thus each of a,b,c has degree <=44. The test polynomials below
    # have degrees <=88, <=89 and <=90, in their listed order.
    first_q = 16
    rows = [coefficients(q) for q in range(first_q, first_q + 91)]
    a, b, c = rows[1]
    assert (a, b, c) == (
        1367432169863264385040621589,
        236827334118626401257039561,
        43971319705548460332837139,
    )
    delta = b*b - a*c
    assert delta == -4040610930973941995066729476797524541048570545321150
    print(f"q=17: Q has coefficients {a}, {b}, {c}; Delta_1={delta}")

    expected_tops = [(108, 60, 24), (156, 72, 0), (48, 12, 0)]
    for i, expected in enumerate(expected_tops):
        newton = newton_coefficients(row[i] for row in rows)
        poly = ordinary_coefficients(newton, first_q)
        assert len(poly) <= 23
        poly += [Fraction(0)] * (23 - len(poly))
        top = tuple(24 * term for term in poly[20:23])
        assert top == expected
        print(f"24*c_{i}: coefficients at q^20, q^21, q^22 are {expected}")

    # Newton expansion is a polynomial identity from 91 evaluations and
    # the degree bound. At integer q>=16, binomial(q-16,j)>=0 and its
    # j=0 term is 1. Strictly positive coefficients imply strict positivity.
    checks = {
        'ac - b^2': [a*c - b*b for a, b, c in rows],
        '18ac - q*b^2': [18*a*c - q*b*b
                          for q, (a, b, c) in enumerate(rows, first_q)],
    }
    checks['39ac - q*(18ac - q*b^2)'] = [
        39*a*c - q*(18*a*c - q*b*b)
        for q, (a, b, c) in enumerate(rows, first_q)
    ]
    for name, values in checks.items():
        newton = newton_coefficients(values)
        assert newton and all(value > 0 for value in newton)
        degree = len(newton) - 1
        lead = Fraction(newton[-1], factorial(degree))
        print(f"{name}: positive for all integer q>=16; degree={degree}, leading={lead}")


if __name__ == '__main__':
    main()
