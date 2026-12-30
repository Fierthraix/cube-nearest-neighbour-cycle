"""Optional numerical exploration of the checkerboard seed from Packomania.
Run with Python, SciPy and NumPy. This file does not enter the proof.
A positive numerical result would require separate exact certification.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.optimize import minimize, milp, LinearConstraint, Bounds
from scipy.sparse.csgraph import connected_components
from scipy.spatial.distance import cdist
import sys
rng=np.random.default_rng(42)
def tour(p):
    n=len(p)
    d=cdist(p,p)
    i,j=np.where(np.triu(d<.405,1))
    c=(d[i,j]-.3)**2+rng.random(len(i))*1e-5
    A=[(i==k)*1.+(j==k) for k in range(n)]
    for _ in range(20):
        h=milp(c,integrality=1,bounds=Bounds(0,1),
               constraints=LinearConstraint(np.array(A),np.full(len(A),2.),[2.]*n+[np.inf]*(len(A)-n)),
               options={'time_limit':1.5,'threads':1})
        if h.x is None: return
        mask=h.x>.5
        adj=np.zeros((n,n),int)
        adj[i[mask],j[mask]]=1
        adj=adj+adj.T
        l,idx=connected_components(adj)
        if l==1:
            path=[0]
            while len(path)<n:
                path.append(next(a for a in np.where(adj[path[-1]])[0] if a not in path))
            return path
        for k in range(l):
            A.append(((idx[i]==k)^(idx[j]==k))*1.)
def improve(p,m=0.00015):
    n=len(p)
    ii,jj=np.where(np.triu(cdist(p,p)<.58,1))
    nn=(jj-ii==1)|(jj-ii==n-1)
    def penalty(x):
        p=x.reshape(-1,3)
        v=p[ii]-p[jj]
        d2=np.einsum('ij,ij->i',v,v)
        r=d2-(.30+m)**2
        r[~nn]=np.minimum(0,d2[~nn]-(.30+2*m)**2)
        gr=v*(4*r[:,None])
        g=np.array([np.bincount(ii,t,minlength=n)-np.bincount(jj,t,minlength=n) for t in gr.T]).T
        return r@r,g.ravel()
    sol=minimize(penalty,p.ravel(),method='L-BFGS-B',jac=True,bounds=[(0.,1.)]*p.size,
          options=dict(maxiter=700,ftol=1e-20,gtol=1e-11,maxcor=20))
    x=np.rint(sol.x.reshape(-1,3)*10**6).astype('int64')
    d=((x[:,None]-x[None,:])**2).sum(2)
    e=d[np.arange(n),np.arange(-1,n-1)]
    imin,jmin=np.triu_indices(n,2)
    k=d[imin[jmin-imin!=n-1],jmin[jmin-imin!=n-1]].min()
    print(n,sol.fun,e.min(),e.max(),k,flush=True)
    if e.min()>=90000000000 and k>e.max():
        print(x.tolist())
        return True
if __name__=="__main__":
    p=np.array([(i/4,j/6,k/4) for k in range(5) for j in range(7)
                for i in range(5) if (i+j+k)%2==0])
    n=len(p)
    assert n==88
    for k in range(6):
        t=tour(p)
        if t is not None:
            if improve(p[t]):
                print('path',list(map(int,t)),flush=True)
                break
        else: print('no tour',n)
