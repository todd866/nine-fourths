import sys,numpy as np; sys.argv=['x','1']
src=open("src/chrom_mean.py").read().split('def ridge')[0].replace("print(","(lambda *a,**k:None)("); exec(src)
def part(x,y,C):
    C=np.c_[np.ones(len(x)),C]; f=lambda v:v-C@np.linalg.lstsq(C,v,rcond=None)[0]; return np.corrcoef(f(x),f(y))[0,1]
for nm,Z,T,ok in (("chromosome21",ZA,Ta,okA),("chromosome21-cell_cycle",ZC,Tc,okC)):
    X=np.load(f"out/{nm}.npz")["X"][ok]; det=np.isfinite(X[:,:,0]).mean(1); z=np.nanmean(X[:,:,0],1); s=size(Z); on=np.nanmean(T,1); n=len(s); order=np.arange(n)
    C=np.c_[det,det**2,z,z**2,*[np.where((order*20//n)==b,1.,0.) for b in range(1,20)]]
    B=[np.corrcoef(s[i],on[i])[0,1] for i in (R.integers(0,n,n) for _ in range(500))]
    print(nm,f"n={n} size vs share of genes on r={np.corrcoef(s,on)[0,1]:+.3f} ± {np.std(B):.3f}; holding detection, depth, imaging batch fixed {part(s,on,C):+.3f}")
    q=np.argsort(np.argsort(s))*5//n; print("   genes on by size fifth, compact -> open:",[round(on[q==a].mean(),3) for a in range(5)])
    if "cycle" in nm:
        for ph in ("G1","G2/S"):
            i=phC==ph; print("   within",ph,i.sum(),np.corrcoef(s[i],on[i])[0,1].round(3),"partial",part(s[i],on[i],C[i][:,:4]).round(3))
# hub excess with uncertainty, by resampling chromosomes
g0,g1=[hubs(sample(mods[k],12000),q0)[0][tuple(I)].sum() for k in (0,1) for q0 in [((D<r2).mean(0))]]
C=Co; w=np.array([(C[a:a+200][:,I[0],I[1]]*C[a:a+200][:,I[1],I[2]]*C[a:a+200][:,I[0],I[2]]).sum() for a in range(0,len(C)-199,200)])/200
b=np.array([w[R.integers(0,len(w),len(w))].mean() for _ in range(2000)])
print("three-way contacts, data over pair-map model",(w.mean()/g0).round(3),"±",(b.std()/g0).round(3),"| over pair map + size",(w.mean()/g1).round(3),"±",(b.std()/g1).round(3))
