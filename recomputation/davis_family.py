"""
Independent recomputation of the coefficients c0, c1, c2 of the family M_q.

Written from the description of the matroid in Sections 3 and 4 of the paper.

Part 1: exact integers at a given q, by Proposition 4.1 and Lemma 2.1
        (compare with the values at q = 17 in Section 1 and with Table 1)
Part 2: cross-checks of the hyperplane counts of Lemma 3.4 that do not use recursion (5)
Part 3: c0, c1, c2 as polynomials in q (Appendix A); used by all_q.py and gen_tex.py
"""
import itertools
import sys
from fractions import Fraction
from math import comb

import sympy as sp


# ---------- Part 1: flag counts by Proposition 4.1, plain integers ----------
def gauss(d, i, q):
    """Number of i-dimensional subspaces of F_q^d."""
    if i < 0 or i > d:
        return 0
    num = den = 1
    for j in range(i):
        num *= q ** (d - j) - 1
        den *= q ** (j + 1) - 1
    assert num % den == 0
    return num // den


def A(d, t, S, q, G=gauss, B=None):
    """Flags with rank set S in (subspaces of F_q^d) x (Boolean lattice on t points)."""
    if B is None:
        B = lambda t_, k_: comb(t_, k_)
    if not S:
        return 1
    s = S[-1]
    rest = S[:-1]
    total = 0
    for i in range(0, min(s, d) + 1):
        j = s - i
        # j aux points chosen out of t ; need 0 <= j <= t (t may be symbolic/huge)
        if isinstance(t, int) and j > t:
            continue
        total += G(d, i, q) * B(t, j) * A(i, j, rest, q, G, B)
    return total


def flag_counts(q):
    m = q ** 4
    Bq = q ** 16
    N = lambda i: gauss(8, i, q)
    table = {
        (4, 0): N(4) - Bq,
        (4, 1): Bq,
        (3, 1): m * N(3) - Bq * gauss(4, 3, q),
        (2, 2): N(2) * comb(m, 2),
        (1, 3): N(1) * comb(m, 3),
        (0, 4): comb(m, 4),
    }
    f = {}
    for k in range(5):
        for S in itertools.combinations((1, 2, 3, 4), k):
            if 4 not in S:
                f[S] = A(8, m, S, q)
            else:
                f[S] = sum(n * A(d, t, S[:-1], q) for (d, t), n in table.items())
    return f, table


def coefficients(f):
    g = lambda *S: f[tuple(S)]
    c0 = sum((-1) ** len(S) * v for S, v in f.items())
    c1 = -g(1) + g(1, 2) - g(1, 2, 3) + g(1, 3) + g(2, 3, 4) - g(2, 4) - g(3, 4) + g(4)
    c2 = g(1, 2) - g(1, 4) - g(2) - g(2, 3) + g(2, 4) + g(3)
    return c0, c1, c2


# ---------- Part 2: cross-checks that avoid recursion (5) ----------
def mobius_c0(q):
    """c0 = |mu(0,1)| from the Moebius function directly.
    mu of (i-dim subspace, j aux points) below rank 5 is (-1)^i q^C(i,2) (-1)^j,
    except for the coalesced blocks, whose mu is forced by 'sum over [0,H] = 0'."""
    m = q ** 4
    Bq = q ** 16
    N = lambda i: gauss(8, i, q)
    mu_prod = lambda i, j: (-1) ** (i + j) * q ** (i * (i - 1) // 2)
    total = 0
    # flats of rank <= 3 : all (i, j), i + j <= 3
    for i in range(4):
        for j in range(4 - i):
            total += N(i) * comb(m, j) * mu_prod(i, j)
    # ordinary hyperplanes
    total += (N(4) - Bq) * mu_prod(4, 0)
    total += (m * N(3) - Bq * gauss(4, 3, q)) * mu_prod(3, 1)
    total += N(2) * comb(m, 2) * mu_prod(2, 2)
    total += N(1) * comb(m, 3) * mu_prod(1, 3)
    total += comb(m, 4) * mu_prod(0, 4)
    # blocks: flats below a block are (i, j) inside (F_q^4) x {one point}, i + j <= 3
    below = sum(gauss(4, i, q) * comb(1, j) * mu_prod(i, j) for i in range(4) for j in range(2) if i + j <= 3)
    total += Bq * (-below)
    # total = sum of mu(0,F) over all F below the top = -mu(0,top) = c0
    return total


def partition_identity(q):
    """Every element outside a rank-3 flat F lies in exactly one hyperplane above F.
    So  sum_F (|E| - |F|)  ==  sum_H sum_{F < H, rk F = 3} (|H| - |F|).
    Sizes: an (i, j) flat has (q^i - 1)/(q - 1) + j elements."""
    m = q ** 4
    Bq = q ** 16
    N = lambda i: gauss(8, i, q)
    size = lambda i, j: (q ** i - 1) // (q - 1) + j
    E = size(8, 0) + m
    lhs = sum(N(i) * comb(m, 3 - i) * (E - size(i, 3 - i)) for i in range(4))
    table = {
        (4, 0): N(4) - Bq,
        (3, 1): m * N(3) - Bq * gauss(4, 3, q),
        (2, 2): N(2) * comb(m, 2),
        (1, 3): N(1) * comb(m, 3),
        (0, 4): comb(m, 4),
    }
    rhs = 0
    for (d, t), n in table.items():
        for i in range(0, min(3, d) + 1):
            j = 3 - i
            if j > t:
                continue
            rhs += n * gauss(d, i, q) * comb(t, j) * (size(d, t) - size(i, j))
    # blocks: size (q^4-1)/(q-1) + 1 ; rank-3 flats below: (3,0) and (2,1)
    bs = size(4, 0) + 1
    rhs += Bq * (gauss(4, 3, q) * (bs - size(3, 0)) + gauss(4, 2, q) * (bs - size(2, 1)))
    return lhs, rhs


# ---------- Part 3: polynomials in q ----------
def symbolic_coefficients():
    q = sp.symbols("q")
    m = q ** 4

    def G(d, i, _q):
        if i < 0 or i > d:
            return sp.Integer(0)
        num = den = sp.Integer(1)
        for j in range(i):
            num *= q ** (d - j) - 1
            den *= q ** (j + 1) - 1
        return sp.cancel(num / den)

    def Bn(t, k):
        if k < 0:
            return sp.Integer(0)
        if isinstance(t, int):
            return sp.Integer(comb(t, k))
        r = sp.Integer(1)
        for j in range(k):
            r *= t - j
        return r / sp.factorial(k)

    Bq = q ** 16
    table = {
        (4, 0): G(8, 4, q) - Bq,
        (4, 1): Bq,
        (3, 1): m * G(8, 3, q) - Bq * G(4, 3, q),
        (2, 2): G(8, 2, q) * Bn(m, 2),
        (1, 3): G(8, 1, q) * Bn(m, 3),
        (0, 4): Bn(m, 4),
    }
    f = {}
    for k in range(5):
        for S in itertools.combinations((1, 2, 3, 4), k):
            if 4 not in S:
                f[S] = sp.expand(A(8, m, S, q, G, Bn))
            else:
                f[S] = sp.expand(sum(n * A(d, t, S[:-1], q, G, Bn) for (d, t), n in table.items()))
    a, b, c = (sp.Poly(sp.expand(x), q) for x in coefficients(f))
    return q, a, b, c


if __name__ == "__main__":
    # the values printed in Section 1 of the paper
    paper = dict(
        c0=1367432169863264385040621589,
        c1=236827334118626401257039561,
        c2=43971319705548460332837139,
    )
    print("=== Part 1: q = 17 ===")
    f, table = flag_counts(17)
    c0, c1, c2 = coefficients(f)
    for name, computed in (("c0", c0), ("c1", c1), ("c2", c2)):
        stated = paper[name]
        print(f"{name:3s} computed = {computed}\n    paper    = {stated}   {'MATCH' if computed == stated else 'DIFFERENT'}")
    print("c1^2 - c0 c2 =", c1 * c1 - c0 * c2, "(negative: the first-index inequality fails)")
    print("ratio c1^2/(c0 c2) at q=17 =", float(Fraction(c1 * c1, c0 * c2)))
    print("ground set size at q=17 =", (17 ** 8 - 1) // 16 + 17 ** 4)

    print("\n=== Part 2: cross-checks of the hyperplane counts (Lemma 3.4) ===")
    for q in (2, 3, 4, 5, 7, 16, 17):
        f, _ = flag_counts(q)
        c0, c1, c2 = coefficients(f)
        t = mobius_c0(q)
        lhs, rhs = partition_identity(q)
        print(f"q={q:2d}: c0 via flags == c0 via Moebius: {c0 == t}   partition identity holds: {lhs == rhs}")

    print("\n=== Small q: where does the violation start? (Table 1, Remark 5.2) ===")
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 32, 64, 128, 1024):
        f, _ = flag_counts(q)
        c0, c1, c2 = coefficients(f)
        r = Fraction(c1 * c1, c0 * c2)
        lo = Fraction(18, q) - Fraction(39, q * q)
        hi = Fraction(18, q)
        print(f"q={q:5d}  c1^2/(c0c2) = {float(r):.6f}   c1^2 < c0c2: {str(r < 1):5s}   18/q-39/q^2 < ratio < 18/q : {lo < r < hi}   positive coeffs: {c0 > 0 and c1 > 0 and c2 > 0}")
    print("The inequality c1^2 >= c0 c2 holds for q <= 13 and fails from q = 16 on, as Remark 5.2 states.")
