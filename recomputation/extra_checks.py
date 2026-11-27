"""
Three smaller checks.

(a) Lemma 2.1 as a proof, not only a test: the three coefficients are known to be
    fixed linear combinations of the 16 flag numbers of a rank-5 lattice.  If the
    test lattices have 16 linearly independent flag vectors, agreement on them
    forces the formulas to be the right ones.
(b) Recursion (5) of the paper against brute-force flag counts in small product lattices.
(c) Remark 6.1 (direct sums): coefficients of Q^k for the family M_q.
"""
import itertools
import random
from fractions import Fraction

import sympy as sp

from kl import (Lattice, rank5_formulas, ptrim, uniform, flats_from_rank_fn, linear_rank_fn,
                projective_points, graphic_K, pmul)
from davis_family import A, flag_counts, coefficients

SUBSETS = [S for k in range(5) for S in itertools.combinations((1, 2, 3, 4), k)]


def unit(n, i, p_len=5):
    return tuple(1 if j == i else 0 for j in range(p_len))


# ---------- (a) ----------
def part_a():
    lattices = []
    lattices.append(("U(5,5)", uniform(5, 5)))
    for n in (6, 7, 8, 9):
        lattices.append((f"U(5,{n})", uniform(5, n)))
    lattices.append(("M(K6)", flats_from_rank_fn(15, linear_rank_fn(graphic_K(6), 2), 5)))
    pg42 = projective_points(5, 2)
    lattices.append(("PG(4,2)", flats_from_rank_fn(len(pg42), linear_rank_fn(pg42, 2), 5)))
    ag = [v for v in pg42 if v[0] == 1]
    lattices.append(("AG(4,2)", flats_from_rank_fn(len(ag), linear_rank_fn(ag, 2), 5)))
    random.seed(7)
    for p, npts, trials in ((2, 12, 5), (2, 16, 4), (3, 11, 5), (3, 14, 4), (5, 10, 4), (5, 12, 3)):
        allpts = projective_points(5, p)
        for t in range(trials):
            while True:
                pts = random.sample(allpts, npts)
                rf = linear_rank_fn(pts, p)
                if rf((1 << npts) - 1) == 5:
                    break
            lattices.append((f"random {npts} pts PG(4,{p}) #{t}", flats_from_rank_fn(npts, rf, 5)))
    rows, ok = [], True
    for name, lv in lattices:
        L = Lattice(lv)
        P, Q = L.compute()
        f = L.flag_counts()
        ok &= ptrim(Q) == ptrim(rank5_formulas(f))
        rows.append([f[S] for S in SUBSETS])
    rk = sp.Matrix(rows).rank()
    print(f"(a) {len(lattices)} rank-5 lattices, Lemma 2.1 agrees on all: {ok}; "
          f"rank of their flag vectors = {rk} (16 = full)")


# ---------- (b) ----------
def part_b():
    cases = []
    # (subspaces of F_2^3) x Boolean(2)
    cases.append((2, 3, 2))
    # (subspaces of F_3^2) x Boolean(3)
    cases.append((3, 2, 3))
    # (subspaces of F_2^4) x Boolean(1)
    cases.append((2, 4, 1))
    # (subspaces of F_2^2) x Boolean(3)
    cases.append((2, 2, 3))
    allok = True
    for p, d, t in cases:
        pts = [v + tuple([0] * t) for v in projective_points(d, p)]
        pts += [tuple([0] * d) + tuple(1 if j == i else 0 for j in range(t)) for i in range(t)]
        r = d + t
        lv = flats_from_rank_fn(len(pts), linear_rank_fn(pts, p), r)
        L = Lattice(lv)
        f = L.flag_counts()
        ok = all(f[S] == A(d, t, S, p) for S in f)
        allok &= ok
        print(f"(b) q={p}, d={d}, t={t}: brute-force flag counts equal recursion (5) for all {len(f)} rank sets: {ok}")
    return allok


# ---------- (c) ----------
def part_c():
    print("(c) Remark 6.1: for a fixed number of copies k, the ratio c_i^2/(c_{i-1} c_{i+1}) at every odd")
    print("    position tends to 0 as q grows.  The remark makes no claim for small q.  At q = 17 the")
    print("    ratios are still above 1; that is expected and is not a failure.")
    qs = (17, 64, 1024, 2 ** 20)
    largest = {2: [], 3: []}
    even_all = True
    for q in qs:
        f, _ = flag_counts(q)
        base = list(coefficients(f))
        for k in (2, 3):
            poly = [1]
            for _ in range(k):
                poly = pmul(poly, base)
            ratios = [Fraction(poly[i] ** 2, poly[i - 1] * poly[i + 1]) for i in range(1, len(poly) - 1)]
            odd = [ratios[i - 1] for i in range(1, len(poly) - 1) if i % 2]
            even_ok = all(ratios[i - 1] > 1 for i in range(1, len(poly) - 1) if i % 2 == 0)
            even_all &= even_ok
            largest[k].append(max(odd))
            print(f"(c) q={q}, k={k}: odd-position ratios {[round(float(v), 5) for v in odd]}; "
                  f"even positions log-concave: {even_ok}")
    decreasing = all(all(x > y for x, y in zip(v, v[1:])) for v in largest.values())
    below_one = all(all(x < 1 for x in v[1:]) for v in largest.values())
    print(f"(c) for each k the largest odd-position ratio decreases as q grows: {decreasing}; "
          f"it is below 1 from q = 64 on: {below_one}; even positions log-concave throughout: {even_all}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
