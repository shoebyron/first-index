"""
Cross-checks between the Lean project and the independent computations.

(1) The Lean file WitnessFlags.lean hard-codes 16 flag counts for q = 17 (data17).
    Compare them with the flag counts computed by davis_family.py.
(2) The Lean spec (PublishedConditions) defines Q by: deg Q < rank/2 and
    Y(x) = sum_F (-1)^(rk M - rk F) mu(M/F) x^(rk M - rk F) Q_{M|F}(x) is palindromic.
    These scripts define Q another way (signed inverse of the Kazhdan-Lusztig polynomial).
    Check on small matroids that this Q satisfies the Lean spec on every interval.
"""
import itertools, random
from davis_family import flag_counts
from kl import (Lattice, uniform, flats_from_rank_fn, linear_rank_fn, projective_points,
                graphic_K, padd, pmul, pscale, ptrim)

# (1) data17 from the Lean file; keys are descending rank lists there
data17 = {
    (): 1, (1,): 436068361, (2,): 657602934109060, (3,): 56455285823866470580,
    (4,): 2209919003925472134455562, (2, 1): 11254174771425480,
    (3, 1): 1927440249853239700060, (4, 1): 44060725488451164890382121,
    (3, 2): 1927440249853239700060, (4, 2): 88033916168367082759132320,
    (4, 3): 48392982739949910524377070, (3, 2, 1): 19678901730912078195960,
    (4, 2, 1): 289256275975304964299768640, (4, 3, 1): 371062065473244806909232170,
    (4, 3, 2): 371062065473244806909232170, (4, 3, 2, 1): 2220550751858136735183436980,
}
f, _ = flag_counts(17)
ok = all(f[tuple(sorted(k))] == v for k, v in data17.items()) and len(f) == len(data17)
print("(1) all 16 flag counts in the Lean file equal the independent counts at q=17:", ok)

# (2) palindromicity of Y on every interval
def check_spec(name, levels):
    L = Lattice(levels); L.compute(); rk = L.rank
    bad = 0; n = 0
    for x in L.flats:
        for y in L.up[x]:
            s = rk[y] - rk[x]
            if s == 0:
                continue
            # degree bound
            if 2 * (len(ptrim(L.Q[(x, y)])) - 1) >= s:
                bad += 1
            Y = []
            for z in L.interval(x, y):
                d = rk[y] - rk[z]
                term = pscale([0] * d + list(L.Q[(x, z)]), (-1) ** d * L.mu[(z, y)])
                Y = padd(Y, term)
            Y = Y + [0] * (s + 1 - len(Y))
            if Y != Y[::-1] or len(Y) != s + 1:
                bad += 1
            n += 1
    print(f"(2) {name:28s} intervals checked: {n:6d}   violations of the Lean spec: {bad}")
    return bad == 0

res = []
res.append(check_spec("U(5,7)", uniform(5, 7)))
res.append(check_spec("M(K6)", flats_from_rank_fn(15, linear_rank_fn(graphic_K(6), 2), 5)))
pg = projective_points(5, 2)
res.append(check_spec("AG(4,2)", flats_from_rank_fn(16, linear_rank_fn([v for v in pg if v[0] == 1], 2), 5)))
random.seed(3)
for p, npts in ((2, 14), (3, 12), (5, 11)):
    allp = projective_points(5, p)
    while True:
        pts = random.sample(allp, npts); rf = linear_rank_fn(pts, p)
        if rf((1 << npts) - 1) == 5: break
    res.append(check_spec(f"random {npts} pts PG(4,{p})", flats_from_rank_fn(npts, rf, 5)))
print("Q satisfies the Lean specification everywhere:", all(res))
