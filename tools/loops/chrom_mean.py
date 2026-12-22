# What the hidden states do: three-way hubs in the replicate experiment, and transcription.
import pickle,sys,numpy as np
src=open("src/chrom_mix.py").read().split('if __name__')[0]; exec(src)
Ks=[int(k) for k in sys.argv[1:]]; mods={K:pickle.load(open(f"out/mix_{K}_1.pkl","rb")) for K in Ks}; mods[0]=pickle.load(open("out/mix_1_0.pkl","rb"))
R=np.random.default_rng(3)
def sample(mod,n):
    cov,pi,w=mod; k=R.choice(len(pi),n,p=pi/pi.sum()); Z=np.empty((n,p,3)); Ls=[np.linalg.cholesky(c) for c in cov]
    for a in range(len(pi)):
        i=np.where(k==a)[0]; s=R.choice(S,len(i),p=w[a]/w[a].sum()); Z[i]=np.einsum('ij,njk->nik',Ls[a],R.normal(size=(len(i),p,3)))*np.sqrt(s)[:,None,None]
    return np.einsum('ij,njk->nik',H,Z)
iu=np.triu_indices(m,1)
def dist(Y): 
    G=np.einsum('nik,njk->nij',Y,Y); d=np.einsum('nii->ni',G); return d[:,:,None]+d[:,None]-2*G
def hubs(Y,q):   # same contact FREQUENCY for every pair (rank matched), so only the joint can differ
    D=dist(Y).astype(np.float32); C=np.zeros(D.shape,np.float32)
    for i,j in zip(*iu):
        t=np.quantile(D[:,i,j],q[i,j]); C[:,i,j]=C[:,j,i]=D[:,i,j]<t
    n=len(C); T=np.einsum('nij,njk,nik->ijk',C,C,C,optimize=True)/n; return T,C
YC=np.einsum('ij,njk->nik',H,ZC); D=dist(YC); r2=np.quantile(D[:,iu[0],iu[1]],.08); q=(D<r2).mean(0)
tri=[(i,j,k) for i in range(m) for j in range(i+4,m) for k in range(j+4,m)]; I=np.array(tri).T
To,Co=hubs(YC,q); obs=To[tuple(I)]; e=q[I[0],I[1]]*q[I[1],I[2]]*q[I[0],I[2]]
print("contact = nearest 8% of pairs; triples",len(tri),"| P(all three)/product of pairs, pooled: data",round(obs.sum()/e.sum(),3))
half=R.permutation(len(YC)); a,b=[hubs(YC[h],q)[0][tuple(I)] for h in (half[::2],half[1::2])]
print("split-half r of triple excess (data ceiling)",np.corrcoef(a-e,b-e)[0,1].round(3))
for K in sorted(mods):
    t,_=hubs(sample(mods[K],12000),q); t=t[tuple(I)]; nm={0:"one shape",1:"one shape + size"}.get(K,f"{K} states")
    print(f"{nm:18s} pooled {t.sum()/e.sum():.3f}  predicts triple map: r={np.corrcoef(t-e,obs-e)[0,1]:.3f}  data/model {obs.sum()/t.sum():.3f}")
# transcription: train state->gene on experiment 1, score in experiment 2
def tx(name,ok):
    d=pickle.load(open(f"out/{name}.tx.pkl","rb")); genes=sorted({g for i in list(d)[:300] for _,g,_ in d[i]}); gi={g:a for a,g in enumerate(genes)}
    M=np.full((len(ok),len(genes)),np.nan)
    for i,v in d.items():
        for _,g,s in v:
            if g in gi: M[i,gi[g]]=s.startswith("on")
    return M[ok],genes
Ta,ga=tx("chromosome21",okA); Tc,gc=tx("chromosome21-cell_cycle",okC); com=[g for g in ga if g in gc]; Ta=Ta[:,[ga.index(g) for g in com]]; Tc=Tc[:,[gc.index(g) for g in com]]
print("genes",len(com),"on-rate",np.nanmean(Ta).round(3),np.nanmean(Tc).round(3))
def post(Z,mod): lp=logp(Z,mod); g=np.exp(lp-lse(lp.reshape(len(Z),-1),1)[:,None,None]); return g.sum(2)
size=lambda Z:np.log((Z**2).sum((1,2)))
def ridge(P,Y,Q,l=30.):
    mu=P.mean(0); P=P-mu; Q=Q-mu; ym=Y.mean(0); return ym,Q@np.linalg.solve(P.T@P+l*np.eye(P.shape[1])*P.var(0).mean(),P.T@(Y-ym))
Fa,Fc=np.nan_to_num(Ta),np.nan_to_num(Tc); s0=lambda Z:np.c_[size(Z),size(Z)**2]
na,nc=np.nanmean(Ta,1),np.nanmean(Tc,1)
print("experiment 1 -> 2, correlation of predicted and actual activity: whole chromosome | mean over single genes")
for K in [k for k in sorted(mods) if k>1]:
    fa,fc=post(ZA,mods[K]),post(ZC,mods[K])
    for nm,P,Q in (("size only",s0(ZA),s0(ZC)),(f"{K} states",fa,fc),("both",np.c_[s0(ZA),fa],np.c_[s0(ZC),fc])):
        P,Q=(P-P.mean(0))/P.std(0),(Q-P.mean(0))/P.std(0)
        _,y=ridge(P,na[:,None],Q); r=np.corrcoef(y[:,0],nc)[0,1]; _,y=ridge(P,Fa,Q); g=[np.corrcoef(y[:,j],Fc[:,j])[0,1] for j in range(len(com)) if Fc[:,j].std()>0]
        print(f"  K={K} {nm:10s} {r:+.3f} | {np.mean(g):+.4f} (genes>0: {np.mean(np.array(g)>0):.2f})")
    G1=phC=="G1"; G2=phC=="G2/S"
    if G2.sum()>50:
        x=fc[G1].mean(0)-fc[G2].mean(0); obsd=np.abs(x).sum(); lab=np.r_[np.ones(G1.sum()),np.zeros(G2.sum())]; f=fc[G1|G2][np.argsort(~(G1[G1|G2]),kind='stable')]
        nul=[np.abs(f[h==1].mean(0)-f[h==0].mean(0)).sum() for h in (R.permutation(lab) for _ in range(500))]; print(f"  K={K} state use differs G1 vs G2/S: {obsd:.3f}, shuffled {np.mean(nul):.3f}, p={np.mean(np.array(nul)>=obsd):.3f}")
