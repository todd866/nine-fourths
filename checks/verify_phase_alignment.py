"""Exact pairwise controls for PhaseAlignment.lean, without an eigensolver.

Run with python3 -B checks/verify_phase_alignment.py. Rational arithmetic
is used for the dynamics. Decimal output only formats selected observables.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, log
from random import Random


def check(p, label):
    if not p:
        raise ArithmeticError(label)


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def lag(u, v):
    return u[0]*v[1]-u[1]*v[0]


def energy(z):
    return sum(dot(u, u) for u in z)


def evolve(z):
    # Evaluate all pair projections directly. No principal axes,
    # component powers, eigenvalue recursion or fitted rate are used.
    t = energy(z)
    return [tuple(sum(dot(u, v)*v[k] for v in z)/t for k in range(2)) for u in z]


def objective(z, u, trial):
    return sum((dot(trial, v)-dot(u, v))**2 + lag(trial, v)**2 for v in z)


def rotate(z):
    return [((3*x+4*y)/5, (3*y-4*x)/5) for x,y in z]


def centre(data):
    n = len(data)
    mean = [F(sum(x[k] for x in data), n) for k in range(2)]
    return [(x-mean[0],y-mean[1]) for x,y in data]


def det(z):
    return sum(x*x for x,y in z)*sum(y*y for x,y in z)-sum(x*y for x,y in z)**2


def test_step(z):
    t = energy(z)
    w = evolve(z)
    t1 = energy(w)
    t2 = energy(evolve(w))
    pairs = sum(lag(u, v)**2 for u,v in product(z, repeat=2))
    check(rotate(w) == evolve(rotate(z)), "phase reference")
    check(2*det(z) == pairs and 2*t*(t-t1) == 3*pairs, "lag loss")
    check(9*t*t1*(t1-t2) == (t-t1)**3, "three readings")
    check(0 <= 4*(t1-t2) <= t-t1, "contraction")
    check(all(sum(v[k] for v in w) == 0 for k in range(2)), "centroid")
    check(det(w) * t**4 == det(z)**3, "rank")
    optimum = F(0)
    for u,v in zip(z,w):
        best = objective(z, u, v)
        optimum += best
        for trial in [u, (F(0), F(0)), (F(2,3),F(-1,2))]:
            check(objective(z,u,trial)-best ==
                  t*sum((a-b)**2 for a,b in zip(v,trial)), "minimiser")
    check(2*optimum == pairs, "residual split")
    return w


def inferred_ratio(t, t1):
    # The rectangular example has rational principal powers. Take this
    # square root before converting to float so contrast never rounds to 1.
    sq = (4*t1-t)/(3*t)
    q = F(isqrt(sq.numerator), isqrt(sq.denominator))
    check(q*q == sq and 0 < q < 1, "exact contrast")
    return (1-q)/(1+q)


def hidden_patterns():
    left = centre([(2,1), (2,-1), (-2,1), (-2,-1)])
    right = [left[0],left[1],left[3],left[2]]
    for n in range(5):
        check(left != right and energy(left) == energy(right), "hidden weak pattern")
        check([x for x,_ in left] == [x for x,_ in right], "shared strong pattern")
        def read(z):
            return [(round(x,6),round(y,6)) for x,y in z]
        check((read(left) == read(right)) == (n >= 3), "six decimal places")
        left, right = evolve(left), evolve(right)


def mirror_test():
    # Store the numerator of each signed reading, with squared errors
    # weighted by 1/T. This avoids introducing irrational square roots.
    z = centre([(2,1), (2,-1), (-2,1), (-2,-1)])
    reflected = [(x,-y) for x,y in z]
    initial = energy(z)
    total = F(0)
    previous = None
    for n in range(5):
        t = energy(z)
        check(t == energy(reflected), "reflected energy")
        signal = F(0)
        for i,j in product(range(len(z)), repeat=2):
            u,v = z[i],z[j]
            a,b = reflected[i],reflected[j]
            check(dot(u,v) == dot(a,b) and lag(u,v) == -lag(a,b), "orientation")
            signal += lag(u,v)**2/t
        if previous is None:
            first = signal
            check(first == F(32,5), "first noise threshold")
        else:
            check(4*signal <= previous, "decay")
        total += signal
        previous = signal
        z, reflected = evolve(z), evolve(reflected)
        check(3*total == 2*(initial-energy(z)) and 3*total <= 4*first, "window")
    # Enumerate all observed values on a small three-mode grid.
    # Antisymmetry lets us store one triangle and count both directions.
    z = centre([(1,0), (0,1), (-1,-1)])
    f = [lag(z[i],z[j]) for i,j in [(0,1),(0,2),(1,2)]]
    power = 2*sum(x*x for x in f)/energy(z)
    for read in product(range(-3,4), repeat=3):
        score = sum(x*y for x,y in zip(read,f))
        plus, minus = [2*sum((x-s*y)**2 for x,y in zip(read,f))/energy(z) for s in (1,-1)]
        check(max(plus,minus) >= power, "disjoint traces")
        check((plus >= power or score > 0) and (minus >= power or score < 0), "one sign")
        check((max(plus,minus) == power) == (read == (0,0,0)), "sharp boundary")


def exchange():
    def power(z,w):
        x,y = z
        a,b = w
        return ((3*x-4*b)**2+(3*y+4*a)**2)/F(25)
    states = list(product(range(-2,3), repeat=2))
    for z,w in product(states, repeat=2):
        p,q = dot(z,z),dot(w,w)
        check(power(z,w)+power(w,z) == p+q, "lossless mixing")
        check(25*(power(z,w)-p) == 16*(q-p)-24*lag(z,w), "exchange")
    check(power((1,0),(1,0)) == 1 and power((1,0),(0,1)) == F(1,25), "phase control")


def infinite_tail():
    # Represent an irrational amplitude sqrt(w)*u by (w,u). The two
    # directions (1,1) and (1,-1) each have a geometric series of weights.
    def power(modes):
        return sum(w*dot(u,u) for w,u in modes)

    def update(modes):
        t = power(modes)
        return [(w, tuple(sum(c*dot(u,v)*v[k] for c,v in modes)/t for k in range(2)))
                for w,u in modes]

    def split(n):
        explicit = [(F(1,4)**k, (1,(-1)**k)) for k in range(n)]
        # Sum the complete two parity tails, with common ratio 1/16.
        return explicit + [(F(1,4)**k/(1-F(1,16)), (1,(-1)**k)) for k in (n,n+1)]

    pair = split(0)
    many = split(16)
    check(power(many) == F(8,3), "infinite power")
    check(sum(w*u[0]*u[1] for w,u in many) == F(4,5), "mixed moment")
    removals = [power(many[:n]+many[n+1:]) for n in range(16)]
    check(removals[:3] == [F(2,3),F(13,6),F(61,24)], "mute three")
    for m in range(2,17):
        spacing = min(removals[k]-removals[k-1] for k in range(1,m))
        check(spacing/2 == F(3,4)*F(1,4)**(m-2), "half spacing")
    # The four-mode rectangle has the same principal ratio, so its
    # intensity sequence is identical after rescaling the input power.
    rectangle = centre([(2,1), (2,-1), (-2,1), (-2,-1)])
    for _ in range(5):
        check(power(many) == power(pair) == F(2,15)*energy(rectangle), "clock match")
        many, pair, rectangle = update(many), update(pair), evolve(rectangle)


def example():
    z = centre([(2,1), (2,-1), (-2,1), (-2,-1)])
    initial = z
    print("event     energy   fraction lost    weak/strong       index")
    for n in range(5):
        t = energy(z)
        a = sum(x*x for x,y in z)
        b = sum(y*y for x,y in z)
        ratio = b/a
        check(ratio == F(1,4)**(3**n), "power iteration")
        check(det(z)>0 and z[0][0]>=F(3,4)*initial[0][0], "finite rank and retention")
        w = test_step(z)
        gap = (a-b)**2/(4*a*b)
        release = (t-energy(w))/t
        check(release*(1+gap) == F(3,4), "conditional gap")
        estimated = inferred_ratio(t, energy(w))
        check(estimated == ratio, "ratio from two intensities")
        reading = log(-log(float(estimated)))/log(3)
        if n == 0:
            offset = reading
        index = reading-offset
        check(abs(index-n)<1e-12, "internal count")
        print(f"{n:5} {float(t):10.6f} {float(release):15.6g} "
              f"{float(ratio):14.6g} {index:11.6f}")
        z = w
    # A different attenuation law can lose intensity and preserve
    # centring but generically violates the three-reading prediction.
    energies = [energy(initial)*F(9,16)**n for n in range(3)]
    a,b,c = energies
    check(9*a*b*(b-c) != (a-b)**3, "alternative attenuation")
    balanced = centre([(1,0),(-1,0),(0,1),(0,-1)])
    check(test_step(balanced) == [(x/2,y/2) for x,y in balanced], "balanced")
    line = centre([(1,1),(-1,-1),(2,2),(-2,-2)])
    check(test_step(line) == line, "locked")
    one_sign = [(F(1),F(0)),(F(2),F(0))]
    check(evolve(one_sign) == one_sign, "uncentred control")


if __name__ == "__main__":
    example()
    hidden_patterns()
    infinite_tail()
    mirror_test()
    exchange()
    rng = Random(296)
    count = 0
    for size in range(3, 9):
        for _ in range(12):
            z = centre([(rng.randrange(-8,9),rng.randrange(-8,9)) for _ in range(size)])
            if energy(z):
                for _ in range(3):
                    z = test_step(z)
                    count += 1
    print("Random rational updates verified", count)
