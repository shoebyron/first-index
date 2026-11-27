"""
Two structural checks.

(1) A small matroid built by the same 'hyperplane coalescence' recipe as the
    Davis family, small enough to compute Q from the definition:
      K = F_4, V = K + K (so PG(3,2), 15 points), free points p_a (a in F_4), r1, r2,
      truncate to rank 5, blocks  P(W_{u,a}) + {p_a, r1, r2},  W = graph of z -> u z + a z^2.
    We verify the result is a matroid (flat axioms, as in Lemma 3.1) and that Lemma 2.1 gives Q.

(2) For the real construction (K = F_{q^4}) at q = 2 and q = 3 (Lemma 3.2): two blocks with the
    same a meet in a subspace of dimension <= 2.  Equivalent to: every nonzero map
    z -> u z + v z^q + w z^{q^2} on F_{q^4} has kernel of F_q-dimension <= 2.
"""
import itertools
import sys

from kl import Lattice, rank5_formulas, ptrim


# ---------- tiny finite fields ----------
class GF:
    """F_{p^n} as polynomials over F_p modulo a monic irreducible `mod` (list, low->high)."""

    def __init__(self, p, mod):
        self.p, self.mod, self.n = p, mod, len(mod) - 1
        self.elems = list(itertools.product(range(p), repeat=self.n))
        assert self._is_field()

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def mul(self, a, b):
        p, n = self.p, self.n
        r = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] = (r[i + j] + x * y) % p
        for d in range(2 * n - 2, n - 1, -1):
            c = r[d]
            if c:
                for k in range(n + 1):
                    r[d - n + k] = (r[d - n + k] - c * self.mod[k]) % p
        return tuple(r[:n])

    def pw(self, a, e):
        r = tuple([1] + [0] * (self.n - 1))
        for _ in range(e):
            r = self.mul(r, a)
        return r

    def _is_field(self):
        zero = tuple([0] * self.n)
        nz = [e for e in self.elems if e != zero]
        return all(self.mul(a, b) != zero for a in nz for b in nz)


def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                cc = rows[i][col]
                rows[i] = [(x - cc * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


# ---------- (1) mini coalescence matroid ----------
def mini():
    F = GF(2, [1, 1, 1])  # F_4 = F_2[x]/(x^2+x+1)
    K = F.elems
    # points of PG(3,2): nonzero vectors of F_2^4 = K + K
    vecs = [z + y for z in K for y in K if any(z + y)]
    nP = len(vecs)  # 15
    idx = {v: i for i, v in enumerate(vecs)}
    aux = {a: nP + i for i, a in enumerate(K)}  # p_a
    r1, r2 = nP + 4, nP + 5
    n = nP + 6

    # subspaces of F_2^4 as bitmasks over the 15 points
    def span_mask(gens):
        S = {tuple([0] * 4)}
        for g in gens:
            S |= {tuple((x + y) % 2 for x, y in zip(s, g)) for s in S}
        return sum(1 << idx[v] for v in S if any(v)), len(S)

    subspaces = {0: {0}}
    for d in range(1, 5):
        subspaces[d] = set()
    for k in range(1, 5):
        for gens in itertools.combinations(vecs, k):
            mask, size = span_mask(gens)
            if size == 2 ** k:
                subspaces[k].add(mask)
    assert [len(subspaces[d]) for d in range(5)] == [1, 15, 35, 15, 1]

    free = [aux[a] for a in K] + [r1, r2]
    # flats of the truncation, rank <= 4: (subspace of dim i) + (j free points), i + j = rank
    levels = [[] for _ in range(6)]
    for i in range(5):
        for S in subspaces[i]:
            for j in range(0, 5 - i):
                for T in itertools.combinations(free, j):
                    levels[i + j].append(S | sum(1 << e for e in T))
    # blocks
    blocks = []
    for u in K:
        for a in K:
            W = [z + F.add(F.mul(u, z), F.mul(a, F.mul(z, z))) for z in K]
            mask = sum(1 << idx[v] for v in W if any(v))
            assert mask in subspaces[2]
            blocks.append(mask | (1 << aux[a]) | (1 << r1) | (1 << r2))
    assert len(set(blocks)) == 16
    # coalesce: drop rank-4 flats inside a block, add the blocks
    hyper = [H for H in levels[4] if not any((H & B) == H for B in blocks)] + blocks
    removed = len(levels[4]) - (len(hyper) - len(blocks))
    levels[4] = hyper
    levels[5] = [(1 << n) - 1]

    # matroid check via flat axioms: flats closed under intersection; covers of F partition E \ F
    allflats = {f: r for r, fl in enumerate(levels) for f in fl}
    full = (1 << n) - 1
    closed = all((x & y) in allflats for x in levels[4] for y in levels[4])
    part_ok = True
    for r in range(5):
        for Fl in levels[r]:
            cover_union, total = Fl, 0
            for G in levels[r + 1]:
                if (G & Fl) == Fl:
                    total += bin(G & ~Fl).count("1")
                    cover_union |= G
            if cover_union != full or total != bin(full & ~Fl).count("1"):
                part_ok = False
    print(f"mini matroid: {n} elements, flats per rank {[len(l) for l in levels]}, "
          f"{len(blocks)} blocks, {removed} old rank-4 flats absorbed")
    print("  hyperplanes closed under intersection:", closed, "| covers partition the complement (matroid):", part_ok)

    L = Lattice(levels)
    P, Q = L.compute()
    f = L.flag_counts()
    print("  P =", P, " Q (from definition) =", Q, " Lemma 2.1 =", ptrim(rank5_formulas(f)), " ->", "OK" if ptrim(Q) == ptrim(rank5_formulas(f)) else "MISMATCH")

    # same matroid WITHOUT coalescence, for contrast
    levels0 = [[] for _ in range(6)]
    for i in range(5):
        for S in subspaces[i]:
            for j in range(0, 5 - i):
                for T in itertools.combinations(free, j):
                    levels0[i + j].append(S | sum(1 << e for e in T))
    levels0[5] = [full]
    L0 = Lattice(levels0)
    P0, Q0 = L0.compute()
    print("  (plain truncation, no blocks: Q =", Q0, " Lemma 2.1 =", ptrim(rank5_formulas(L0.flag_counts())), ")")


# ---------- (2) kernel dimensions in the real construction ----------
def kernel_check(p, mod):
    F = GF(p, mod)  # F_{p^4}
    K = F.elems
    zero = tuple([0] * 4)
    basis = [tuple(1 if i == j else 0 for j in range(4)) for i in range(4)]
    fr1 = [F.pw(e, p) for e in basis]       # z^q on basis
    fr2 = [F.pw(e, p * p) for e in basis]   # z^{q^2} on basis
    worst = 0
    count = 0
    for u in K:
        mu_rows = [F.mul(u, e) for e in basis]
        for v in K:
            mv_rows = [F.mul(v, e) for e in fr1]
            for w in K:
                if u == zero and v == zero and w == zero:
                    continue
                rows = [F.add(F.add(mu_rows[i], mv_rows[i]), F.mul(w, fr2[i])) for i in range(4)]
                ker = 4 - rank_mod_p(rows, p)
                worst = max(worst, ker)
                count += 1
    print(f"q={p}: checked {count} nonzero maps z -> uz + vz^q + wz^(q^2) on F_(q^4); largest kernel dimension = {worst} (needs <= 2)")


if __name__ == "__main__":
    mini()
    kernel_check(2, [1, 1, 0, 0, 1])   # x^4 + x + 1
    kernel_check(3, [2, 1, 0, 0, 1])   # x^4 + x + 2
