"""
Independent check of Lemma 2.1 of the paper.

Computes the Kazhdan-Lusztig polynomial P and the inverse Kazhdan-Lusztig
polynomial Q of a matroid straight from their defining recursions on the
lattice of flats, then compares the coefficients of Q with the flag-count
formulas of Lemma 2.1 on 19 matroids of rank five.

Definitions used (Elias-Proudfoot-Wakefield; Gao-Xie):
  P_xx = 1;  deg P_xy < rk[x,y]/2;
  t^s P_xy(1/t) = sum_{x<=z<=y} chi_xz(t) P_zy(t)
  Q_xx = 1;  sum_{x<=z<=y} (-1)^{rk z - rk x} P_xz(t) Q_zy(t) = 0   (x<y)
"""
import itertools
import sys
from collections import defaultdict


# ---------- polynomial helpers (lists of ints, index = degree) ----------
def padd(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += v
    return r


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def pscale(a, c):
    return [c * v for v in a]


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


# ---------- lattice of flats ----------
class Lattice:
    def __init__(self, flats_by_rank):
        """flats_by_rank: list (index = rank) of lists of bitmask ints."""
        self.flats = []
        self.rank = {}
        for r, fl in enumerate(flats_by_rank):
            for f in fl:
                self.flats.append(f)
                self.rank[f] = r
        self.top_rank = len(flats_by_rank) - 1
        self.bottom = flats_by_rank[0][0]
        self.top = flats_by_rank[-1][0]
        self.by_rank = flats_by_rank
        # up[x] = flats >= x, sorted by rank
        self.up = {}
        for x in self.flats:
            self.up[x] = [y for y in self.flats if (x & y) == x]

    def interval(self, x, y):
        return [z for z in self.up[x] if (z & y) == z]

    def compute(self):
        rk = self.rank
        mu = {}
        chi = {}
        P = {}
        Q = {}
        # Moebius function and characteristic polynomials
        for x in self.flats:
            for y in self.up[x]:  # sorted by rank ascending
                if y == x:
                    mu[(x, y)] = 1
                else:
                    mu[(x, y)] = -sum(mu[(x, z)] for z in self.interval(x, y) if z != y)
        for x in self.flats:
            for z in self.up[x]:
                s = rk[z] - rk[x]
                c = [0] * (s + 1)
                for w in self.interval(x, z):
                    c[rk[z] - rk[w]] += mu[(x, w)]
                chi[(x, z)] = c
        # P, by increasing interval rank
        pairs = [(x, y) for x in self.flats for y in self.up[x]]
        pairs.sort(key=lambda p: rk[p[1]] - rk[p[0]])
        for (x, y) in pairs:
            s = rk[y] - rk[x]
            if s == 0:
                P[(x, y)] = [1]
                continue
            R = []
            for z in self.interval(x, y):
                if z == x:
                    continue
                R = padd(R, pmul(chi[(x, z)], P[(z, y)]))
            R = R + [0] * (s + 1 - len(R))
            # t^s P(1/t) - P(t) = R ; deg P < s/2
            p = [-R[i] for i in range(s + 1) if 2 * i < s]
            # sanity: R must be antisymmetric-compatible: R[s-i] = -R[i] for 2i<s, R[s/2]=0
            for i in range(s + 1):
                if 2 * i < s:
                    assert R[s - i] == -R[i], "KL recursion inconsistent"
                elif 2 * i == s:
                    assert R[i] == 0, "KL recursion inconsistent (middle)"
            P[(x, y)] = ptrim(p)
        # Q, by increasing interval rank
        for (x, y) in pairs:
            s = rk[y] - rk[x]
            if s == 0:
                Q[(x, y)] = [1]
                continue
            acc = []
            for z in self.interval(x, y):
                if z == x:
                    continue
                sign = -1 if (rk[z] - rk[x]) % 2 else 1
                acc = padd(acc, pscale(pmul(P[(x, z)], Q[(z, y)]), sign))
            Q[(x, y)] = ptrim(pscale(acc, -1))
        self.mu, self.chi, self.P, self.Q = mu, chi, P, Q
        return P[(self.bottom, self.top)], Q[(self.bottom, self.top)]

    def flag_counts(self):
        """f_S for S subset of {1..top_rank-1}: number of chains with rank set S."""
        r = self.top_rank
        f = {}
        for k in range(r):
            for S in itertools.combinations(range(1, r), k):
                if not S:
                    f[S] = 1
                    continue
                # DP: number of chains ending at each flat
                cur = {x: 1 for x in self.by_rank[S[0]]}
                for a, b in zip(S, S[1:]):
                    nxt = defaultdict(int)
                    for x, c in cur.items():
                        for y in self.by_rank[b]:
                            if (x & y) == x:
                                nxt[y] += c
                    cur = nxt
                f[S] = sum(cur.values())
        return f


def rank5_formulas(f):
    """The rank-five formulas of Lemma 2.1."""
    g = lambda *S: f[tuple(S)]
    c0 = sum((-1) ** len(S) * v for S, v in f.items())
    c1 = -g(1) + g(1, 2) - g(1, 2, 3) + g(1, 3) + g(2, 3, 4) - g(2, 4) - g(3, 4) + g(4)
    c2 = g(1, 2) - g(1, 4) - g(2) - g(2, 3) + g(2, 4) + g(3)
    return [c0, c1, c2]


# ---------- matroid constructions ----------
def flats_from_rank_fn(n, rankfn, r):
    """Build flats level by level from a rank oracle on bitmasks."""
    full = (1 << n) - 1

    def closure(S):
        rs = rankfn(S)
        c = S
        for e in range(n):
            if not (S >> e) & 1 and rankfn(S | (1 << e)) == rs:
                c |= 1 << e
        return c

    levels = [[closure(0)]]
    for k in range(r):
        nxt = set()
        for F in levels[-1]:
            for e in range(n):
                if not (F >> e) & 1:
                    nxt.add(closure(F | (1 << e)))
        levels.append(sorted(nxt))
    assert levels[-1] == [full], "top flat is not the ground set"
    return levels


def uniform(r, n):
    return flats_from_rank_fn(n, lambda S: min(bin(S).count("1"), r), r)


def linear_rank_fn(vectors, p):
    """rank oracle for columns `vectors` (tuples) over GF(p)."""
    cache = {}

    def rank(S):
        if S in cache:
            return cache[S]
        rows = [list(vectors[e]) for e in range(len(vectors)) if (S >> e) & 1]
        rk = 0
        ncol = len(vectors[0])
        col = 0
        while rk < len(rows) and col < ncol:
            piv = None
            for i in range(rk, len(rows)):
                if rows[i][col] % p:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            inv = pow(rows[rk][col], -1, p)
            rows[rk] = [(v * inv) % p for v in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][col] % p:
                    c = rows[i][col]
                    rows[i] = [(a - c * b) % p for a, b in zip(rows[i], rows[rk])]
            rk += 1
            col += 1
        cache[S] = rk
        return rk

    return rank


def projective_points(d, p):
    pts = []
    for v in itertools.product(range(p), repeat=d):
        if any(v):
            first = next(x for x in v if x)
            if first == 1:
                pts.append(v)
    return pts


def graphic_K(n):
    """Graphic matroid of the complete graph K_n, as vectors over GF(2)."""
    vecs = []
    for i, j in itertools.combinations(range(n), 2):
        v = [0] * (n - 1)
        if i < n - 1:
            v[i] = 1
        if j < n - 1:
            v[j] = 1
        vecs.append(tuple(v))
    return vecs


def check(name, levels, verbose=True):
    L = Lattice(levels)
    P, Q = L.compute()
    f = L.flag_counts()
    formula = ptrim(rank5_formulas(f))
    ok = ptrim(Q) == formula
    if verbose:
        nfl = sum(len(l) for l in levels)
        print(f"{name:42s} flats={nfl:5d}  P={P}  Q={Q}  Lemma 2.1={formula}  {'OK' if ok else 'MISMATCH'}")
    return ok, P, Q


if __name__ == "__main__":
    import random

    results = []
    # known values first (sanity of the implementation, any rank)
    L = Lattice(uniform(3, 4)); P, Q = L.compute(); print("U(3,4): P", P, "Q", Q, "(known P = 1+2t)")
    L = Lattice(flats_from_rank_fn(6, linear_rank_fn(graphic_K(4), 2), 3)); P, Q = L.compute(); print("M(K4): P", P, "Q", Q, "(known P = 1+t)")
    L = Lattice(uniform(4, 4)); P, Q = L.compute(); print("Boolean rank 4: P", P, "Q", Q, "(known P = Q = 1)")

    print("\nRank-5 tests of Lemma 2.1:")
    results.append(check("Boolean U(5,5)", uniform(5, 5))[0])
    for n in (6, 7, 8, 9):
        results.append(check(f"Uniform U(5,{n})", uniform(5, n))[0])
    results.append(check("Graphic M(K6)", flats_from_rank_fn(15, linear_rank_fn(graphic_K(6), 2), 5))[0])
    pg42 = projective_points(5, 2)
    results.append(check("Projective geometry PG(4,2)", flats_from_rank_fn(len(pg42), linear_rank_fn(pg42, 2), 5))[0])
    ag = [v for v in pg42 if v[0] == 1]
    results.append(check("Affine geometry AG(4,2)", flats_from_rank_fn(len(ag), linear_rank_fn(ag, 2), 5))[0])
    random.seed(20261125)
    for p, npts, trials in ((2, 14, 4), (3, 13, 4), (5, 12, 3)):
        allpts = projective_points(5, p)
        for t in range(trials):
            while True:
                pts = random.sample(allpts, npts)
                rf = linear_rank_fn(pts, p)
                if rf((1 << npts) - 1) == 5:
                    break
            results.append(check(f"Random {npts} points in PG(4,{p}) #{t+1}", flats_from_rank_fn(npts, rf, 5))[0])
    print("\nAll rank-5 tests agree with Lemma 2.1:", all(results), f"({sum(results)}/{len(results)})")
