# Does pacing from outside make loops fade? Flicker windows vs the rest that follows each, same person, same frequency, same count.
import wfdb,warnings,glob,sys,numpy as np
from itertools import combinations
from scipy.signal.windows import dpss
from scipy.signal import butter,sosfiltfilt
from scipy.stats import wilcoxon
warnings.filterwarnings("ignore"); rng=np.random.default_rng(0); fs=250; n=1000
CH=[1,17,20,35,36,46,58,68,86,95,100,115,125,149,152,169,182,201,223]; tap=dpss(n,3,5); tt=np.arange(n)/fs
tri=np.array(list(combinations(range(len(CH)),3))).T; NF=[6.66,7.5,8.57,10,12]; REF=sys.argv[1] if len(sys.argv)>1 else "avg"
sos=butter(4,[2,40],"bandpass",fs=fs,output="sos")
def windows(r):
    x=wfdb.rdrecord(f"data/ssvep/{r}").p_signal; x=np.nan_to_num(x); x=sosfiltfilt(sos,x-x.mean(0),axis=0)
    sd=x.std(0); good=(sd>0)&(sd<5*np.median(sd))
    x=x[:,CH]-(x[:,good].mean(1,keepdims=True) if REF=="avg" else x[:,[93,189]].mean(1,keepdims=True))
    a=wfdb.rdann(f"data/ssvep/{r}","win"); s=[p for p,k in zip(a.sample,a.symbol) if k=="("]; e=[p for p,k in zip(a.sample,a.symbol) if k==")"]; f=[float(u) for u,k in zip(a.aux_note,a.symbol) if k=="("]
    for b,c,q in zip(s,e,f):
        if c+1125+1<=len(x): yield q,x[b+125:b+1125],x[c+125:c+1125]
def F(W,f): W=W-W.mean(0); return np.einsum('kt,tc,t->kc',tap,W,np.exp(-2j*np.pi*f*tt))      # tapers x sites
def C(Fs): S=np.einsum('eki,ekj->eij',Fs,Fs.conj()); d=np.sqrt(np.einsum('eii->ei',S).real); return S/(d[:,:,None]*d[:,None])
def stat(c,reps=40):   # split-half products: zero on average when there is no loop
    i,j,k=tri; a,b,g=c[:,i,j],c[:,j,k],c[:,k,i]; T=a*b*g; N=len(T); o=[]
    for _ in range(reps):
        p=rng.permutation(N); h=[p[:N//2],p[N//2:]]; ref=np.exp(-1j*np.angle(a.mean(0)*b.mean(0)*g.mean(0)))
        u=[T[q].mean(0)/np.abs(T[q]).mean(0) for q in h]; v=[(T[q].mean(0)*np.exp(-1j*np.angle(a[q].mean(0)*b[q].mean(0)*g[q].mean(0))))/np.abs(T[q]).mean(0) for q in h]
        o.append(((u[0].imag*u[1].imag).mean(),(v[0].imag*v[1].imag).mean()))
    iu=np.triu_indices(c.shape[1],1); return (*np.mean(o,0),np.abs(c[:,iu[0],iu[1]]).mean())
subs=sorted({g[-9:-5] for g in glob.glob("data/ssvep/*.dat")}); R=[]
print("reference",REF,"\nsubject n | loop^2 x1000: flicker, rest, rest+injected clock | beyond pairs x1000: same | coherence same | off-frequency loop^2: flicker, rest")
for s in subs:
    D={f:[] for f in NF}
    for g in sorted(glob.glob(f"data/ssvep/{s}*.dat")):
        for q,a,b in windows(g[-9:-4]): D[min(NF,key=lambda f:abs(f-q*1.03))].append((q,a,b))
    out=[];w=[]
    for f,v in D.items():
        q=np.median([z[0] for z in v]); Fa=np.array([F(z[1],z[0]) for z in v]); Fb=np.array([F(z[2],z[0]) for z in v])
        Sa,Sb=[np.einsum('eki,ekj->ij',Z,Z.conj())/len(Z) for Z in (Fa,Fb)]; l,V=np.linalg.eigh(Sa-Sb); amp=V[:,-1]*np.sqrt(max(l[-1],0))
        line=np.einsum('kt->k',tap); line=line/np.linalg.norm(line); th=np.exp(2j*np.pi*rng.random(len(v)))
        Fc=Fb+np.einsum('e,k,c->ekc',th,line,amp)
        off=q+1.6; Oa=np.array([F(z[1],z[0]+1.6) for z in v]); Ob=np.array([F(z[2],z[0]+1.6) for z in v])
        out.append([stat(C(Z)) for Z in (Fa,Fb,Fc,Oa,Ob)]); w.append(len(v))
    o=np.average(np.array(out),0,weights=w); R.append(o); n_=sum(w)
    print(s,n_,"|",*(f"{o[k,0]*1e3:6.1f}" for k in range(3)),"|",*(f"{o[k,1]*1e3:6.1f}" for k in range(3)),"|",*(f"{o[k,2]:.2f}" for k in range(3)),"|",*(f"{o[k,0]*1e3:6.1f}" for k in (3,4)),flush=True)
R=np.array(R); np.save(f"out/ssvep_{REF}.npy",R)
def cmp(a,b,m,nm): x,y=R[:,a,m]*1e3,R[:,b,m]*1e3; print(f"{nm:46s} {x.mean():6.1f} vs {y.mean():6.1f}  lower in {(x<y).sum()}/{len(x)}  p={wilcoxon(x,y).pvalue:.3f}")
cmp(0,1,0,"loop: flicker vs rest"); cmp(2,1,0,"loop: rest+injected clock vs rest"); cmp(0,2,0,"loop: flicker vs rest+injected clock"); cmp(3,4,0,"loop, 1.6 Hz off: flicker vs rest")
cmp(0,1,1,"beyond pairs: flicker vs rest"); cmp(0,2,1,"beyond pairs: flicker vs injected"); print("rest loop above zero in",(R[:,1,0]>0).sum(),"flicker",(R[:,0,0]>0).sum())
