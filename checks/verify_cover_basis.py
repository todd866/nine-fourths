"""Check: the cover map is a property of a sparse representative, not of the rank.

Backs docs/NINE_FOURTHS.md §0 and Unification/NineFourthsCover.lean. Finds rank-7
decompositions of the 2x2 matrix-multiplication tensor locally (no published factorization is
used), verifies each by reconstructing the tensor, and compares their support with Strassen's.
Generic optima are dense, so every term covers every index triple and the fibres carry no
information; Strassen is a sparse representative of the same rank. Run:
  uv run -q --no-project --with numpy python3 checks/verify_cover_basis.py

Find rank-R decompositions of the n x n matrix-multiplication tensor by alternating least
squares with regularisation and restarts, then measure how evenly their terms cover the n^3
index triples. No published factorization is used: every decomposition here is found locally
and verified by reconstructing the tensor.

fibre(t) = #{(i,k,j) : U[t,(i,k)] != 0 and V[t,(k,j)] != 0 and W[t,(i,j)] != 0}
The record pays n^3 registrations in total; the whole pays R. Uniform cover would make every
fibre n^3/R. We report max/mean, which is what the max reading of the ticks needs to be O(1),
and a = log(max)/log(n), which is the exponent the max reading gives d = omega/a from."""
import sys, numpy as np

def mm_tensor(n):
    T = np.zeros((n*n, n*n, n*n))
    for i in range(n):
        for k in range(n):
            for j in range(n):
                T[i*n+k, k*n+j, i*n+j] = 1.0
    return T

def als(T, R, rng, iters=4000, lam=0.08, tol=1e-10):
    d = T.shape[0]
    A = [rng.standard_normal((d, R))*0.5 for _ in range(3)]
    unf = [T.reshape(d, -1), T.transpose(1,2,0).reshape(d,-1), T.transpose(2,0,1).reshape(d,-1)]
    for it in range(iters):
        l = lam * max(0.0, 1 - it/(0.7*iters))
        for m in range(3):
            B, C = A[(m+1) % 3], A[(m+2) % 3]
            K = np.einsum('ir,is->rs', B, B) * np.einsum('ir,is->rs', C, C)
            Kr = np.einsum('ar,br->abr', B, C).reshape(-1, R)
            A[m] = np.linalg.solve(K + (l+1e-9)*np.eye(R), Kr.T @ unf[m].T).T
    return A

def err(T, A):
    return np.linalg.norm(T - np.einsum('ir,jr,kr->ijk', *A)) / np.linalg.norm(T)

def round_clean(A, thr):
    B = [np.where(np.abs(x) < thr, 0.0, x) for x in A]
    return B

def fibres(A, n, thr):
    U, V, W = [np.abs(x) > thr for x in A]          # support masks, shape (n^2, R)
    R = A[0].shape[1]; out = np.zeros(R, int)
    for t in range(R):
        u = U[:, t].reshape(n, n); v = V[:, t].reshape(n, n); w = W[:, t].reshape(n, n)
        c = 0
        for i in range(n):
            for k in range(n):
                if not u[i, k]: continue
                for j in range(n):
                    if v[k, j] and w[i, j]: c += 1
        out[t] = c
    return out

STRASSEN = (
 [[[1,0],[0,1]],[[0,0],[1,1]],[[1,0],[0,0]],[[0,0],[0,1]],[[1,1],[0,0]],[[-1,0],[1,0]],[[0,1],[0,-1]]],
 [[[1,0],[0,1]],[[1,0],[0,0]],[[0,1],[0,-1]],[[-1,0],[1,0]],[[0,0],[0,1]],[[1,1],[0,0]],[[0,0],[1,1]]],
 [[[1,0],[0,1]],[[0,0],[1,-1]],[[0,1],[0,1]],[[1,0],[1,0]],[[-1,1],[0,0]],[[0,0],[0,1]],[[1,0],[0,0]]])

def check_basis_dependence(seed=1, tries=8):
    n, R = 2, 7
    T = mm_tensor(n); rng = np.random.default_rng(seed)
    gen = [A for _ in range(tries) for A in [als(T, R, rng)] if err(T, A) < 1e-6]
    assert gen, 'no exact decomposition found'
    full = 3 * n * n * R
    for A in gen:
        thr = 1e-4 * max(np.abs(x).max() for x in A)
        nz = sum(int((np.abs(x) > thr).sum()) for x in A)
        f = fibres(A, n, thr)
        assert nz == full, f'generic optimum not dense: {nz} of {full}'
        assert (f == n ** 3).all(), f'dense optimum should cover every triple with every term: {f}'
    S = [np.array(X, float).reshape(R, -1).T for X in STRASSEN]
    assert err(T, S) < 1e-12, 'Strassen does not reconstruct the tensor'
    nzS = sum(int((np.abs(x) > 1e-9).sum()) for x in S)
    fS = fibres(S, n, 1e-9)
    assert nzS == 36 and sorted(fS, reverse=True) == [2, 1, 1, 1, 1, 1, 1], (nzS, fS)
    print(f'{len(gen)} exact rank-7 decompositions found locally')
    print(f'  generic: {full} of {full} nonzeros, every fibre {n**3} = n^3, so a = 3 and the max')
    print(f'           reading would give d = omega/3 = {np.log(R)/np.log(n)/3:.3f}')
    print(f'  Strassen: {nzS} of {full} nonzeros, fibres {sorted(fS, reverse=True)}, a = 1')
    print('  so fibres are a property of the sparse representative, not of the rank:')
    print('  the cover map depends on a choice of basis, while n^3 and the rank do not.')

if __name__ == '__main__':
    if len(sys.argv) == 1:
        check_basis_dependence(); sys.exit()
    n, R, tries = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    T = mm_tensor(n); rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
    best = []
    for s in range(tries):
        A = als(T, R, rng)
        e = err(T, A)
        if e < 1e-6:
            # discrete support: threshold relative to each factor's own scale
            thr = 1e-4 * max(np.abs(x).max() for x in A)
            f = fibres(A, n, thr)
            if f.sum() >= n**3:      # every triple covered at least once
                best.append((e, f))
        print(f'  try {s+1}/{tries}  relative error {e:.2e}' + ('  kept' if e < 1e-6 else ''), flush=True)
    if not best:
        print(f'n={n} R={R}: no exact decomposition found'); sys.exit()
    print(f'\nn={n} R={R}: {len(best)} exact decompositions; record pays n^3={n**3}, mean fibre {n**3/R:.4f}')
    for e, f in best[:6]:
        print(f'  fibres {sorted(f, reverse=True)}  max/mean {f.max()/f.mean():.3f}  a={np.log(f.max())/np.log(n):.3f}')
    mx = np.array([f.max() for _, f in best]); mn = np.array([f.mean() for _, f in best])
    print(f'  over all: max/mean median {np.median(mx/mn):.3f} range [{(mx/mn).min():.3f},{(mx/mn).max():.3f}]'
          f'   a median {np.median(np.log(mx)/np.log(n)):.3f}   omega<=log R/log n = {np.log(R)/np.log(n):.4f}   3-omega={3-np.log(R)/np.log(n):.4f}')
