import sys,numpy as np
# bin loci (10 x 50 kb = 500 kb), average positions; one row per imaged chromosome copy
def load(path,start=10400001,step=50000,b=10,nb=72):
    cells={};phase={};tx={}
    with open(path) as f:
        h=f.readline().rstrip('\n').split('\t'); cc=len(h)==9
        for l in f:
            w=l.rstrip('\n').split('\t')
            try: z,x,y=float(w[0]),float(w[1]),float(w[2])
            except ValueError: continue
            if not(np.isfinite(z) and np.isfinite(x) and np.isfinite(y)): continue
            p=int(w[3].split(':')[1].split('-')[0]); c=int(w[4])
            cells.setdefault(c,[]).append(((p-start)//step,z,x,y))
            if cc: phase[c]=w[8]
            if len(w)>6 and w[6]: tx.setdefault(c,[]).append(((p-start)//step,w[5],w[6]))
    return cells,phase,tx
if __name__=="__main__":
    for name in sys.argv[2:]:
        cells,phase,tx=load(f"{sys.argv[1]}/{name}.tsv")
        L=max(r[0] for v in cells.values() for r in v)+1
        A=np.full((len(cells),L,3),np.nan,np.float32); ks=sorted(cells)
        for i,c in enumerate(ks):
            v=np.array(cells[c]); A[i,v[:,0].astype(int)]=v[:,1:]
        np.savez_compressed(f"out/{name}.npz",X=A,phase=np.array([phase.get(c,'') for c in ks]),ids=np.array(ks))
        import pickle; pickle.dump({i:tx.get(c,[]) for i,c in enumerate(ks)},open(f"out/{name}.tx.pkl","wb"))
        obs=np.isfinite(A[:,:,0]); print(name,A.shape,"loci ever seen",obs.any(0).sum(),"detected",obs[:,obs.any(0)].mean().round(3),
          {p:int(sum(1 for q in phase.values() if q==p)) for p in set(phase.values())},"tx",list(tx.items())[:1])
