# Loop strength of site triangles inside one episode. One shared rhythm (any delays) + independent site noise => 0 exactly in expectation.
import re,glob,itertools,numpy as np
from scipy.signal.windows import dpss
fs=1000; rng=np.random.default_rng(1)
def rec(p,r):
    h=open(f"data/iaf/iaf{p}_{r}.hea").read().splitlines(); nc=int(h[0].split()[1])
    names=[l.split()[-1] for l in h[1:1+nc]]; x=np.fromfile(f"data/iaf/iaf{p}_{r}.dat","<i2").reshape(-1,nc).astype(float)
    cs=[i for i,n in enumerate(names) if n.startswith("CS")]; return x[:,cs]
def coef(X,win,NW=3,K=6,env=True):
    n=int(win*fs); E=len(X)//n; W=X[:E*n].reshape(E,n,-1); W=W-W.mean(1,keepdims=True)
    t=dpss(n,NW,K); F=np.fft.rfft(W[:,None]*t[None,:,:,None],axis=2); return F,np.fft.rfftfreq(n,1/fs)      # E,K,f,c
def coh(F): # average over tapers and frequencies
    S=np.einsum('ekfi,ekfj->eij',F,F.conj()); d=np.sqrt(np.einsum('eii->ei',S).real); return S/(d[:,:,None]*d[:,None]+1e-12)
def loops(F,sel):
    a,b=coh(F[:,0::2][:,:,sel]),coh(F[:,1::2][:,:,sel]); out=[]
    for i,j,k in itertools.combinations(range(a.shape[1]),3):
        Ta=a[:,i,j]*a[:,j,k]*a[:,k,i]; Tb=b[:,i,j]*b[:,j,k]*b[:,k,i]; out.append((Ta,Tb))
    Ta,Tb=np.array([o[0] for o in out]),np.array([o[1] for o in out])
    return (Ta.imag*Tb.imag).sum(0),(np.abs(Ta)*np.abs(Tb)).sum(0),np.abs(a)[:, *np.triu_indices(a.shape[1],1)].mean()
def one_clock(F,sel):
    # same sites, same per-episode power and best single shared rhythm; the rest of each site's power becomes independent noise
    f=F[:,:,sel]; E,K,Q,c=f.shape; S=np.einsum('ekfi,ekfj->eij',f,f.conj())/(K*Q); G=np.zeros_like(f)
    for e in range(E):
        d=np.sqrt(S[e].diagonal().real)+1e-12; R=S[e]/np.outer(d,d); w,v=np.linalg.eigh(R)
        a=v[:,-1]*np.sqrt(max((w[-1]-1)/(1-(np.abs(v[:,-1])**4).sum()),0)) ; a*=np.minimum(1,.999/np.maximum(np.abs(a),1e-9))
        g=lambda *s:(rng.normal(size=s)+1j*rng.normal(size=s))/2**.5
        G[e]=d*(a*g(K,Q,1)+np.sqrt(1-np.abs(a)**2)*g(K,Q,c))
    return G
dx={1:"fib",2:"fib",3:"fib",4:"fib",5:"FLUTTER",6:"fib",7:"mixed",8:"FLUTTER"}
print("patient dx | per site-region: rate Hz, coherence, loop strength (one-clock control)")
for win in (2.,4.):
    print("episode",win,"s")
    for p in range(1,9):
        N=D=n0=d0=0; row=[]
        for r in ("svc","ivc","tva","afw"):
            X=rec(p,r); F,fr=coef(X,win); P=(np.abs(F)**2).mean((0,1)); P=(P/P.sum(0)).mean(1); ok=(fr>=3)&(fr<=10)
            f0=fr[ok][P[ok].argmax()]; sel=np.where(np.abs(fr-f0)<=1.0)[0]
            a,b,c=loops(F,sel); G=one_clock(F,sel); u,v,cc=loops(G,np.arange(len(sel)))
            N+=a.sum();D+=b.sum();n0+=u.sum();d0+=v.sum(); row.append(f"{r} {f0:.1f} {c:.2f}/{cc:.2f} {a.sum()/b.sum():+.3f} ({u.sum()/v.sum():+.3f})")
        print(p,f"{dx[p]:8s}",f"ALL {N/D:+.3f} (one clock {n0/d0:+.3f}) |"," | ".join(row),flush=True)
