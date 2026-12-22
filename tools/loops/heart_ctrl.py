# Harder one-clock control: every site = a fixed filter of ONE real electrode's trace (real delays, real waveform, real drift) + independent noise with the residual's own spectrum.
import sys,numpy as np; sys.argv=['x']
src=open("src/heart_loop.py").read().split('dx={1:')[0]; exec(src)
dx={1:"fib",2:"fib",3:"fib",4:"fib",5:"FLUT",6:"fib",7:"mixed",8:"FLUT"}
from scipy.signal import csd,welch
def driven(X,j,nper=1024):
    n=len(X); s=X[:,j]; Y=np.empty_like(X); S=np.fft.rfft(s,n); fr=np.fft.rfftfreq(n,1/fs)
    f,Pss=welch(s,fs,nperseg=nper)
    for i in range(X.shape[1]):
        if i==j: Y[:,i]=s; continue
        _,Psx=csd(s,X[:,i],fs,nperseg=nper); H=Psx/Pss
        h=np.interp(fr,f,H.real)+1j*np.interp(fr,f,H.imag); drv=np.fft.irfft(S*h,n); res=X[:,i]-drv
        # residual kept with its spectrum AND its slow envelope, phases randomised in 2 s blocks independently per site
        b=2000; z=res.copy()
        for k in range(0,n-b+1,b):
            q=np.fft.rfft(res[k:k+b]); z[k:k+b]=np.fft.irfft(np.abs(q)*np.exp(2j*np.pi*rng.random(len(q))),b)
        Y[:,i]=drv+z
    return Y
def strength(X,win,half):
    F,fr=coef(X,win); P=(np.abs(F)**2).mean((0,1)); P=(P/P.sum(0)).mean(1); ok=(fr>=3)&(fr<=10); f0=fr[ok][P[ok].argmax()]
    sel=np.where(np.abs(fr-f0)<=half)[0]; return F,sel,f0
R=[]
print("pt dx region | coherence | loop | one real driver: mean over the 5 choices, max | episodes")
for p in range(1,9):
    for r in ("svc","ivc","tva","afw"):
        X=rec(p,r); F,sel,f0=strength(X,4.,.5); a,b,c=loops(F,sel); L=a.sum()/b.sum()
        bs=[]; E=len(a)
        for _ in range(300): i=rng.integers(0,E,E); bs.append(a[i].sum()/b[i].sum())
        q=[]; cc=[]
        for j in range(X.shape[1]):
            G,_=coef(driven(X,j),4.); u,v,k=loops(G,sel); q.append(u.sum()/v.sum()); cc.append(k)
        R.append((p,c,L,np.std(bs),np.mean(q),np.max(q),np.mean(cc)))
        print(p,dx[p],r,f"| {c:.2f} (ctrl {np.mean(cc):.2f}) | {L:+.3f} ± {np.std(bs):.3f} | {np.mean(q):+.3f} {np.max(q):+.3f} | {E}",flush=True)
R=np.array(R); np.save("out/heart.npy",R)
print("above every driver by >2 se:",int((R[:,2]-R[:,5]>2*R[:,3]).sum()),"of",len(R),"| mean loop",R[:,2].mean().round(4),"control",R[:,4].mean().round(4))
pt=np.array([[R[R[:,0]==p][:,k].mean() for k in (1,2,4)] for p in range(1,9)]); print("per patient coherence, loop, control\n",pt.round(3))
fl=np.isin(R[:,0],[5,7,8]); A=np.c_[np.ones(len(R)),R[:,1],fl]; co=np.linalg.lstsq(A,np.log(np.maximum(R[:,2],1e-3)),rcond=None)[0]
print("corr(log loop, coherence)",np.corrcoef(np.log(np.maximum(R[:,2],1e-3)),R[:,1])[0,1].round(3),"flutter effect on log loop after coherence",co[2].round(2))
