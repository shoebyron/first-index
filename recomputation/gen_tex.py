"""Generate the machine-written parts of the paper (polynomials, table rows) so no digit is typed by hand."""
import sympy as sp
from fractions import Fraction
from davis_family import symbolic_coefficients, flag_counts, coefficients

q, a, b, c = symbolic_coefficients()
x = sp.symbols("x")
out = []

def poly_tex(P, name, per_line=4):
    cs = [sp.Rational(k) * 24 for k in P.all_coeffs()]          # 24*P has integer coefficients
    assert all(k.q == 1 for k in cs)
    deg = P.degree()
    terms = []
    for i, k in enumerate(cs):
        e = deg - i
        if k == 0:
            continue
        sign = "-" if k < 0 else "+"
        mag = abs(int(k))
        mono = "" if e == 0 else ("q" if e == 1 else f"q^{{{e}}}")
        coef = f"{mag}" if (mag != 1 or e == 0) else ""
        terms.append((sign, f"{coef}{mono}"))
    lines, cur = [], []
    for j, (s, t) in enumerate(terms):
        piece = (t if (j == 0 and s == "+") else f"{s}{t}")
        cur.append(piece)
        if len(cur) == per_line:
            lines.append(cur); cur = []
    if cur:
        lines.append(cur)
    body = " \\\\\n  &\\quad ".join("".join(l) for l in lines)
    return f"24\\,{name}(q) &= {body}"

out.append("\\newcommand{\\PolyTable}{%\n\\begin{align*}\n" + ", \\\\[4pt]\n".join(
    [poly_tex(a, "C_0"), poly_tex(b, "C_1"), poly_tex(c, "C_2")]) + ".\n\\end{align*}}")

# checks of the certificate
D = a * c - b * b
U = 18 * a * c - sp.Poly(q, q) * b * b
L = 39 * a * c - sp.Poly(q, q) * U
info = {}
for nm, P in (("D", D), ("U", U), ("L", L)):
    sh = sp.Poly(P.as_expr().subs(q, x + 16), x)
    cs = sh.all_coeffs()
    info[nm] = (P.degree(), P.LC(), all(k > 0 for k in cs), len(cs))
print("certificate (degree, leading coeff, ALL shifted coefficients strictly positive, #coeffs):", info)
print("degrees and leading coefficients of C0, C1, C2:", [(P.degree(), P.LC()) for P in (a, b, c)])
print("next coefficients:", [P.all_coeffs()[:3] for P in (a, b, c)])
r = sp.series((b.as_expr() ** 2 / (a.as_expr() * c.as_expr())).subs(q, 1 / x), x, 0, 4)
print("ratio expansion:", r)
roots = [sp.N(rt, 8) for rt in sp.Poly(D.as_expr(), q).real_roots()]
print("real roots of D:", roots)

# table rows
rows = []
for qq in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 32):
    f, _ = flag_counts(qq)
    c0, c1, c2 = coefficients(f)
    assert (c0, c1, c2) == tuple(int(P.eval(qq)) for P in (a, b, c))
    n = (qq ** 8 - 1) // (qq - 1) + qq ** 4
    ratio = Fraction(c1 * c1, c0 * c2)
    rows.append(f"{qq} & {n:,} & {float(ratio):.4f} \\\\".replace(",", "{,}"))
out.append("\\newcommand{\\RatioRows}{%\n" + "\n".join(rows) + "}")
f, _ = flag_counts(17); c0, c1, c2 = coefficients(f)
out.append(f"\\newcommand{{\\Czero}}{{{c0}}}\n\\newcommand{{\\Cone}}{{{c1}}}\n\\newcommand{{\\Ctwo}}{{{c2}}}\n\\newcommand{{\\DeltaOne}}{{{c1*c1-c0*c2}}}")
open("generated.tex", "w").write("\n\n".join(out) + "\n")
print("wrote generated.tex")
