"""
Part 3: the bounds of Theorem 1 for every q >= 16.

a = c0, b = c1, c = c2 are polynomials in q.  Define
   D = a c - b^2          (D > 0  <=>  Delta_1 < 0)
   U = 18 a c - q b^2     (U > 0  <=>  ratio < 18/q)
   L = 39 a c - q U       (L > 0  <=>  ratio > 18/q - 39/q^2)

Check 1 (mine):  substitute q = x + 16 and look at the coefficients.
                 All coefficients >= 0 and constant term > 0  =>  positive for every real q >= 16.
Check 2 (the note's): Newton forward differences at q = 16, 17, ..., 106.
"""
import sympy as sp

from davis_family import symbolic_coefficients, flag_counts, coefficients

q, a, b, c = symbolic_coefficients()
print("degrees of c0, c1, c2 as polynomials in q:", a.degree(), b.degree(), c.degree())
print("leading terms:", a.LT(), b.LT(), c.LT())
print("coefficients rational (denominators):", sorted({sp.Rational(k).q for P in (a, b, c) for k in P.all_coeffs()}))

# the symbolic polynomials reproduce the integer computation
for qq in (2, 3, 16, 17, 19, 25):
    f, _ = flag_counts(qq)
    assert coefficients(f) == tuple(int(P.eval(qq)) for P in (a, b, c)), qq
print("symbolic polynomials agree with direct integer computation at q = 2, 3, 16, 17, 19, 25")

D = a * c - b * b
U = 18 * a * c - sp.Poly(q, q) * b * b
L = 39 * a * c - sp.Poly(q, q) * U
x = sp.symbols("x")
print()
for name, Pp in (("D", D), ("U", U), ("L", L)):
    shifted = sp.Poly(Pp.as_expr().subs(q, x + 16), x)
    cs = shifted.all_coeffs()
    allnonneg = all(k >= 0 for k in cs)
    print(f"{name}: degree {Pp.degree()}, leading term {Pp.LT()}; after q = x+16: "
          f"all coefficients >= 0: {allnonneg}; constant term > 0: {cs[-1] > 0}")
    if not allnonneg:
        # fall back to exact real-root count on [16, oo)
        nroots = sp.Poly(Pp.as_expr(), q).count_roots(16, sp.oo)
        print(f"   real roots of {name} in [16, oo): {nroots};  value at 16 positive: {Pp.eval(16) > 0}")

# the note's certificate: forward differences of the values at q = 16..106
print("\nNewton forward-difference certificate (the note claims 44, 43, 43 positive entries, rest zero):")
for name, Pp in (("D", D), ("U", U), ("L", L)):
    row = [Pp.eval(16 + i) for i in range(91)]
    firsts = []
    while row:
        firsts.append(row[0])
        row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    pos = sum(1 for v in firsts if v > 0)
    zero = sum(1 for v in firsts if v == 0)
    neg = sum(1 for v in firsts if v < 0)
    # are the positives an initial segment?
    initial = all(v > 0 for v in firsts[:pos]) and all(v == 0 for v in firsts[pos:])
    print(f"{name}: positive {pos}, zero {zero}, negative {neg}; positives form an initial run followed only by zeros: {initial}")

# asymptotics of the ratio
r = sp.series((b.as_expr() ** 2 / (a.as_expr() * c.as_expr())).subs(q, 1 / x), x, 0, 4)
print("\nratio c1^2/(c0 c2) as q -> infinity (x = 1/q):", r)

# where exactly does D change sign (real q)?
roots = sp.Poly(D.as_expr(), q).real_roots()
print("largest real root of D:", max(sp.N(rt, 12) for rt in roots))
print("positivity of c0, c1, c2 for q >= 2 (coefficients after q = x+2 all >= 0):",
      [all(k >= 0 for k in sp.Poly(P.as_expr().subs(q, x + 2), x).all_coeffs()) for P in (a, b, c)])
