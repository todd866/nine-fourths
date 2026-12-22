import sys,numpy as np
src=open("src/heart_ctrl.py").read().split('def strength')[0]; exec(src)
from itertools import combinations
def signed(X,sel=None,win=2.):
    F,fr=coef(X,win)
    if sel is None:
        P=(np.abs(F)**2).mean((0,1)); P=(P/P.sum(0)).mean(1); ok=(fr>=3)&(fr<=10); f0=fr[ok][P[ok].argmax()]; sel=np.where(np.abs(fr-f0)<=.5)[0]
    C=coh(F[:,:,sel]); out=[]
    for i,j,k in combinations(range(C.shape[1]),3):
        a,b,c=C[:,i,j],C[:,j,k],C[:,k,i]; T=a*b*c; n=len(T)
        def ph(ix): return np.angle(T[ix].mean()),np.angle(a[ix].mean()*b[ix].mean()*c[ix].mean())
        l,q=ph(np.arange(n)); bl=max(1,n//40)   # bootstrap over runs of episodes
        B=np.array([ph((rng.integers(0,n,(n//bl+1,1))+np.arange(bl)).ravel()[:n]%n) for _ in range(200)])
        w=lambda x:np.angle(np.exp(1j*x)); se=np.sqrt((w(B[:,0]-l)**2).mean()); sd=np.sqrt((w(B[:,0]-B[:,1]-(l-q))**2).mean())
        out.append((l,se,w(l-q),sd,abs(T.mean())/np.abs(T).mean()))
    return np.array(out),sel
print("each cell: median |loop phase| deg, share of triangles >3 se | beyond averaged pairs: median deg, share >3 se | sign constancy")
dat=[];ctl=[]
f=lambda o:f"{np.degrees(np.median(np.abs(o[:,0]))):5.1f} {np.mean(np.abs(o[:,0])>3*o[:,1]):.2f} | {np.degrees(np.median(np.abs(o[:,2]))):5.1f} {np.mean(np.abs(o[:,2])>3*o[:,3]):.2f} | {o[:,4].mean():.2f}"
for p in range(1,9):
    for r in ("svc","ivc","tva","afw"):
        X=rec(p,r); o,sel=signed(X); g=np.concatenate([signed(driven(X,j),sel)[0] for j in range(5)]); dat.append(o); ctl.append(g)
        print(p,dx[p],r,"DATA",f(o),"  DRIVER",f(g),flush=True)
D,G=np.concatenate(dat),np.concatenate(ctl); print("ALL DATA",f(D)," DRIVER",f(G))
for nm,s in (("fib",[1,2,3,4,6]),("flutter/mixed",[5,7,8])):
    ix=[4*(p-1)+k for p in s for k in range(4)]; print(nm,"DATA",f(np.concatenate([dat[i] for i in ix]))," DRIVER",f(np.concatenate([ctl[i] for i in ix])))
