"""Common-harmonic comparison dynamics for a circle and the 27-state control."""
import math
from fractions import Fraction

import numpy as np
from scipy.linalg import expm


SECTORS = [1] + [16]*10 + [256]*16


def active(n):
    return [a for a, degree in enumerate(SECTORS) if n % degree == 0]


def incidence(n, isolated=None):
    channels = active(n)
    rows = []
    for i, a in enumerate(channels):
        for j, b in enumerate(channels[:i]):
            if isolated in (a, b):
                continue
            row = np.zeros(len(channels))
            row[i], row[j] = 1, -1
            rows.append(row)
    return np.array(rows).reshape(-1,len(channels))


def check_collective_coordinate():
    # Truncate two infinite populations to check the mean / fluctuation equations.
    rng = np.random.default_rng(731)
    systems = []
    for dim, seed in ((64,0.7+0.4j),(1024,-0.3+0.8j)):
        z = rng.normal(size=dim)+1j*rng.normal(size=dim)
        systems.append(z-z.mean()+seed)
    def relax(z, duration):
        m = z.mean()
        radius2 = 1/(1+(1/abs(m)**2-1)*math.exp(-2*duration))
        return math.sqrt(radius2)*m/abs(m)+(z-m)*math.exp(-duration)
    def phase(z,w):
        q = w.mean()*z.mean().conjugate()
        return q/abs(q)
    a,b = systems
    final = [relax(z,8.0) for z in systems]
    for z,y in zip(systems,final):
        assert abs(abs(y.mean())-1)<1e-6
        assert np.allclose(y-y.mean(),(z-z.mean())*math.exp(-8))
        dt=1e-6
        m=z.mean()
        assert np.max(abs((relax(z,dt)-z)/dt + z-m-(1-abs(m)**2)*m))<1e-5
    rot=np.exp(0.47j)
    assert abs(phase(*final)-phase(a,b))<1e-12
    assert abs(phase(rot*a,rot*b)-phase(a,b))<1e-12
    # A coupling 1-cos(theta) has positive curvature at the pinned minimum.
    assert abs(2*(1-math.cos(0.001))/0.001**2-1) < 1e-6
    print("Two finite bulk populations: damped deviations, retained relative angle, gauge check passed.")


def check_fibers():
    # Average literal roots of a common phase. Only a multiple of q survives.
    for theta in (0.17,1.03):
        for q in (1,2,3,16):
            roots = (theta+2*np.pi*np.arange(q))/q
            for k in range(0,2*q+2):
                mean = np.exp(1j*k*roots).mean()
                expected = np.exp(1j*(k//q)*theta) if k%q==0 else 0
                assert abs(mean-expected)<2e-13


def check_lock():
    full, retained = 0, 0
    for n in range(1,513):
        b = incidence(n)
        d = b.shape[1]
        vals = np.linalg.eigvalsh(b.T @ b)
        assert np.allclose(vals, [0]+[d]*(d-1),atol=1e-11)
        full += d
        retained += np.count_nonzero(abs(vals)<1e-10)
    assert (full,retained)==(864,512)
    print(f"Ranks 1..512: {full} microscopic amplitudes, {retained} common amplitudes.")
    for n in (8,16,256):
        b = incidence(n)
        d = b.shape[1]
        eq = np.ones((d,d))/d
        L = b.T @ b
        t = 0.35
        heat = expm(-t*L)
        assert np.allclose(heat,eq+math.exp(-t*d)*(np.eye(d)-eq),atol=1e-12)
        print(f"rank {n:3}: raw {d:2}, surviving 1, heat trace at 0.35 = {np.trace(heat):.9f}")
    b = incidence(256,isolated=26)
    assert np.count_nonzero(abs(np.linalg.eigvalsh(b.T @ b))<1e-10)==2
    print("Isolating one active 256-cover leaves two independent records at rank 256.")


def staged_write(n, steps):
    old, target = active(n),active(2*n)
    assert set(old)<=set(target)
    counts = (len(old),len(target)-len(old))
    d,h = counts
    if not h:
        return 1.0
    state = np.array([1/math.sqrt(d) if a in old else 0 for a in target])
    angle = math.atan(math.sqrt(h/d))
    for j in range(1,steps+1):
        theta = angle*j/steps
        gain = math.sqrt(d/h)*math.tan(theta)
        # Build the actual difference measurements. Each new channel learns
        # gain times any old channel; equal-type pairs compare directly.
        rows = []
        for i,a in enumerate(target):
            for l,b in enumerate(target[:i]):
                row = np.zeros(d+h)
                row[i],row[l] = 1.0,-1.0
                if (a in old)!=(b in old):
                    row[i if a in old else l] *= gain
                rows.append(row)
        B = np.array(rows)
        rates,vecs = np.linalg.eigh(B.T @ B)
        assert abs(rates[0]) < 1e-10 and rates[1] >= d-1e-10
        mode = vecs[:,0]
        state = mode*np.dot(mode,state)
    measured = np.dot(state,state)
    assert abs(measured-math.cos(angle/steps)**(2*steps))<1e-11
    return measured


def check_trace():
    # A non-diagonal test operator X = D V*, with D a periodic diagonal.
    # Compute both finite traces by their actions on the basis.
    rng = np.random.default_rng(13)
    for N in (30,31):
        for n,j in ((2,0),(3,2),(5,1)):
            m = (N+n-1-j)//n
            v = np.zeros((N,m), dtype=int)
            v[n*np.arange(m)+j,np.arange(m)] = 1
            x = rng.integers(-5,6,(m,N))
            assert np.trace(v @ x) == np.trace(x @ v)
    for n,j in ((2,0),(3,2),(5,1),(6,5)):
        for N in (31,128,1027):
            cutoff = (N+n-1-j)//n
            diag = lambda m: (m*m+2)%7
            left = sum(diag((k-j)//n) for k in range(N) if k%n==j)
            right = sum(diag(k) for k in range(cutoff))
            assert left == right
        N = 2**16
        M = (N+n-1-j)//n
        estimate = -math.log(M/N)
        assert abs(estimate-math.log(n)) < n/N
        print(f"cover {n}, branch {j}: -log(range density) {estimate:.8f}, limit {math.log(n):.8f}")
    for p in (2,3):
        N=2**16
        for n in (1,4,7):
            observed = math.log((N//n)/(N//(p*n)))
            assert abs(observed-math.log(p))<2*p*n/N
    assert Fraction(1,6)==Fraction(1,2)*Fraction(1,3)


def main():
    if not __debug__:
        raise SystemExit("Run the checks with assertions enabled.")
    check_collective_coordinate()
    check_fibers()
    check_lock()
    check_trace()
    for n in (7,8,128):
        print(f"double {n}: power at 1,8,64 lock steps =",
              *[f"{staged_write(n,k):.8f}" for k in (1,8,64)])


if __name__=='__main__':
    main()
