# Same average pair map, how many collective states? Mixture of Gaussian chains with a per-chromosome size.
# Rotation-blind: the 3 axes are independent draws of one 65-site chain. Total mean-square distance map is the same for every K.
import sys,numpy as np,warnings
warnings.filterwarnings("ignore")
rng=np.random.default_rng(0)
B=10
def prep(name):
    d=np.load(f"out/{name}.npz"); X=d["X"]; n,L,_=X.shape
    Y=np.stack([np.nanmedian(X[:,i:i+B],axis=1) for i in range(0,L-L%B,B)],1)
    seen=np.isfinite(Y[:,:,0]).mean(0)>.5; Y=Y[:,seen]; ok=np.isfinite(Y).all((1,2))
    return Y[ok].astype(float),np.where(seen)[0],ok,d["phase"][ok]
A,bins,okA,_=prep("chromosome21"); C,b2,okC,phC=prep("chromosome21-cell_cycle"); assert (bins==b2).all()
m=A.shape[1]; H=np.linalg.qr(np.c_[np.ones(m),np.eye(m)[:,1:]])[0][:,1:]   # drop the centre of mass
def proj(Y,sc=None):
    Z=np.einsum('ij,njk->nik',H.T,Y); sc=np.sqrt((Z**2).mean((0,1))) if sc is None else sc
    return Z/sc,sc
ZA,sc=proj(A); ZC,_=proj(C,None)
p=ZA.shape[1]; print("chromosomes",len(ZA),len(ZC),"sites",m)
S=np.exp(np.linspace(-1.6,1.6,13)); 
def quad(Z,cov):
    L=np.linalg.cholesky(cov); W=np.linalg.solve(L,Z.transpose(1,0,2).reshape(p,-1)); return (W**2).sum(0).reshape(len(Z),3).sum(1),2*np.log(np.diag(L)).sum()
def lse(a,ax): 
    M=a.max(ax,keepdims=True); return (M+np.log(np.exp(a-M).sum(ax,keepdims=True))).squeeze(ax)
def logp(Z,mod):
    cov,pi,w=mod; out=np.empty((len(Z),len(cov),len(S)))
    for k in range(len(cov)):
        q,ld=quad(Z,cov[k])
        out[:,k]=-1.5*(p*np.log(2*np.pi)+ld)-1.5*p*np.log(S)-.5*q[:,None]/S+np.log(w[k]+1e-300)+np.log(pi[k])
    return out
def fit(Z,K,nu,scale=True,it=60,seed=0):
    r=np.random.default_rng(seed); n=len(Z); S0=np.einsum('nik,njk->ij',Z,Z)/(3*n)
    cov=[]
    for k in range(K):
        i=r.choice(n,max(200,n//(2*K)),replace=False); cov.append((np.einsum('nik,njk->ij',Z[i],Z[i])+3*400*S0)/(3*len(i)+1200))
    if K==1: cov=[S0]
    pi=np.ones(K)/K; w=np.ones((K,len(S)))/len(S)
    if not scale: w[:]=0; w[:,len(S)//2]=1
    for t in range(it):
        lp=logp(Z,(cov,pi,w)); g=np.exp(lp-lse(lp.reshape(n,-1),1)[:,None,None])
        nk=g.sum((0,2)); pi=(nk+1)/(n+K)
        if scale: w=(g.sum(0)+1)/(nk[:,None]+len(S))
        G=(g/S).sum(2)
        # shrink each state toward the common map
        base=np.einsum('n,nik,njk->ij',G.sum(1),Z,Z,optimize=True)/(3*n)
        cov=[(np.einsum('n,nik,njk->ij',G[:,k],Z,Z,optimize=True)+3*nu*base)/(3*(nk[k]+nu)) for k in range(K)]
    return cov,pi,w
def score(Z,mod): return lse(logp(Z,mod).reshape(len(Z),-1),1)/np.log(2)
if __name__=="__main__":
    perm=rng.permutation(len(ZA)); tr,te=perm[:len(perm)*3//4],perm[len(perm)*3//4:]
    b0=None
    print("K  size  shrink | held-out gain, bits per chromosome (se) | in the replicate experiment (se)")
    for K,scale in [(1,False),(1,True),(2,True),(4,True),(8,True),(16,True),(32,True)]:
        best=None
        for nu in ([0] if K==1 else [30,100,300]):
            # choose shrinkage on an inner split only
            inn=tr[:len(tr)*4//5]; val=tr[len(tr)*4//5:]
            v=score(ZA[val],fit(ZA[inn],K,nu,scale,40)).mean() if K>1 else 0
            if best is None or v>best[0]: best=(v,nu)
        mod=fit(ZA[tr],K,best[1],scale); a=score(ZA[te],mod); c=score(ZC,mod)
        if b0 is None: b0=(a,c)
        f=lambda x: f"{x.mean():8.1f} ({x.std()/len(x)**.5:.1f})"
        print(K,scale,best[1],"|",f(a-b0[0]),"|",f(c-b0[1]),flush=True)
        import pickle; pickle.dump(mod,open(f"out/mix_{K}_{int(scale)}.pkl","wb"))
