from sympy import symbols, Matrix, expand, factor, gamma, Rational, Poly, simplify, pi
x1,x2,x3,x4=symbols('x1 x2 x3 x4'); X=[x1,x2,x3,x4]
def nambu(f,g,h):
    # {f,g,h} on S^3 = det[x; grad f; grad g; grad h] (ambient 4x4, outward normal)
    M=Matrix([X,[f.diff(v) for v in X],[g.diff(v) for v in X],[h.diff(v) for v in X]]); return expand(M.det())
def sint(p):  # integral over unit S^3 of a polynomial
    tot=0
    for mon,c in Poly(expand(p),*X).terms():
        if any(a%2 for a in mon): continue
        tot+=c*2*gamma(Rational(mon[0]+1,2))*gamma(Rational(mon[1]+1,2))*gamma(Rational(mon[2]+1,2))*gamma(Rational(mon[3]+1,2))/gamma(Rational(sum(mon)+4,2))
    return simplify(tot)
print("vol", sint(1))
print("{x1,x2,x3} =", nambu(x1,x2,x3))
f1=x1*x2*x3; f2=x1*(x2**2-x3**2); f3=x1*(x2**2-x4**2)
b=nambu(f1,f2,x4); print("{f1,f2,x4} restricted vs claim:", factor(b))
claim=x1*(x2**2+x3**2)*(x2**2+x3**2-2*x1**2)
print("diff on sphere-poly level:", factor(expand(b-claim)))
print("<{f1,f2,f3},x4> =", sint(nambu(f1,f2,f3)*x4))
print("-<{f1,f2,x4},f3> =", -sint(b*f3), " claim", -pi**2/240)
