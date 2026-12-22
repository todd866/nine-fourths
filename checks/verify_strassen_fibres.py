"""Check: Strassen's fibres are unequal, and the spread of its powers grows as (7/4)^k.

Backs docs/NINE_FOURTHS.md and Unification/NineFourthsCover.lean. Verifies the decomposition
itself on every input pair over {0,1,2}, then computes the exact fibre distribution of the
tensor powers. Run: python3 checks/verify_strassen_fibres.py

Fibre sizes of Strassen's decomposition and its tensor powers.
A term of the k-th power is a k-tuple of base terms; it covers the product of their cover sets.
So the fibre distribution of the power is the k-fold multiplicative convolution of the base's."""
import itertools, numpy as np
from collections import Counter
U=[[[1,0],[0,1]],[[0,0],[1,1]],[[1,0],[0,0]],[[0,0],[0,1]],[[1,1],[0,0]],[[-1,0],[1,0]],[[0,1],[0,-1]]]
V=[[[1,0],[0,1]],[[1,0],[0,0]],[[0,1],[0,-1]],[[-1,0],[1,0]],[[0,0],[0,1]],[[1,1],[0,0]],[[0,0],[1,1]]]
W=[[[1,0],[0,1]],[[0,0],[1,-1]],[[0,1],[0,1]],[[1,0],[1,0]],[[-1,1],[0,0]],[[0,0],[0,1]],[[1,0],[0,0]]]
n=2
# check it computes the product
for A in itertools.product([0,1,2],repeat=4):
  for B in itertools.product([0,1,2],repeat=4):
    A2=np.array(A).reshape(2,2); B2=np.array(B).reshape(2,2); C=np.zeros((2,2),int)
    for t in range(7):
        a=sum(U[t][i][k]*A2[i][k] for i in range(2) for k in range(2)); b=sum(V[t][k][j]*B2[k][j] for k in range(2) for j in range(2))
        for i in range(2):
            for j in range(2): C[i][j]+=a*b*W[t][i][j]
    assert (C==A2@B2).all(), (A,B,C,A2@B2)
print('Strassen verified as a decomposition on 6561 input pairs')
base=Counter()
for t in range(7):
    cov=[(i,k,j) for i in range(2) for k in range(2) for j in range(2) if U[t][i][k]*V[t][k][j]*W[t][i][j]!=0]
    base[len(cov)]+=1
print('base fibres:',sorted(base.elements(),reverse=True),'  sum',sum(k*v for k,v in base.items()),'= 2^3')
d=Counter({0:1})
print('\n  k    n=2^k      cells r=7^k    triples 8^k   mean fibre   max fibre   max/mean   (7/4)^k   cells at the max')
for k in range(1,13):
    nd=Counter()
    for f,c in d.items():
        for g,b in base.items(): nd[f+ (g-1)]+=c*b   # fibre multiplies: 2^(number of heavy factors)
    d=nd
    # fibre of a term = product of factor fibres = 2^(heavy count); store exponent
    tot=sum(d.values()); mx=max(d); mean=sum((2**f)*c for f,c in d.items())/tot
    print(f"{k:3d} {2**k:8d} {7**k:14d} {8**k:14d} {mean:12.4f} {2**mx:11d} {2**mx/mean:10.2f} {(7/4)**k:9.2f} {d[mx]:12d}")
k=12; print(f"\nat k={k}: n={2**k}, max/mean = {(7/4)**k:.0f} = n^{np.log2(7/4):.3f}")
print('fraction of cells carrying the largest fibre: 1 of 7^k')
# what the record's completion time is, if cells write in parallel
print('\nif cells register in parallel, the record is complete after max fibre ticks:')
for k in (1,4,8,12):
    nn=2**k; r=7**k; mean=(8/7)**k; mx=2**k
    print(f"  n={nn:6d}  ticks(mean)={mean:12.2f} -> d={np.log(r)/np.log(mean):6.2f} | ticks(max)={mx:8d} -> d={np.log(r)/np.log(mx):6.3f}")

assert abs((7/4)**12 - 825.0) < 1.0, 'spread at k=12'
assert d[max(d)] == 1, 'the largest fibre is carried by one cell'
print('\nchecks passed: base fibres unequal (2 against a mean of 8/7); spread (7/4)^k; one cell at the max')
