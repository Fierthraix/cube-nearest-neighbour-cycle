import sys
from math import comb, factorial, lcm
from functools import lru_cache
from fractions import Fraction as R
import numpy as np
import csv, re
from itertools import permutations
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
K=20
S=10**8
D=10**9
J=range(K+1)
cut=R(182905,1000000)

def split(lo,hi):
    return np.array([[sum(comb(j,a)*comb(K-j,i-a)*hi**a*(1-hi)**(j-a)*lo**(i-a)*(1-lo)**(K-j-i+a)
      for a in range(max(0,i+j-K),min(i,j)+1)) for j in J] for i in J],dtype=object)
@lru_cache(None)
def basis(lo,hi):
    cheb=np.array([[sum(R((-1)**r * comb(2*n,2*r) * comb(K-n,j-r),comb(K,j))
      for r in range(min(n,j)+1)) for j in J] for n in J],dtype=object)
    b=cheb@split(lo,hi)
    den=lcm(*(v.denominator for v in b.flat))
    return np.array([int(v*den) for v in b.flat],dtype=object).reshape(b.shape),den
def scaled(U,d):
    return np.array([-((-v*S)//d) for v in U.flat],dtype=np.int64).reshape(U.shape)
def Q():
    a=[R(0)]+[R(4**i,2*i*i*comb(2*i,i)) for i in range(1,K+1)]
    a[-1]*=R(8,7)
    q=np.array([sum(a[i]*R(comb(j,i),comb(K,i)) for i in range(j+1)) for j in J],dtype=object)
    return scaled(q@split(R(0),R(3,4)),1)
def prepare(rows,beta,n,gap,idx,eps,err):
    U=np.full((K+1,)*3,0,dtype=object)
    den=6*D**3*n
    for f,c,m in rows:
        for a in permutations(f):
            U[a]+=n*(c*D*D if gap else -2*c*m*D)
    add=-eps if gap else (1-err+R(sum(c*m*m for _,c,m in rows),D**3)+R(beta,D)*(R(108,n)-sum(idx)))
    assert (add*den).denominator==1
    U[0,0,0]+=int(add*den)
    for j in reversed(idx):
        B,d=basis(R(0),R(3,4)) if gap else (basis(cut,R(1,4)) if j else basis(R(0),cut))
        den*=d
        U=np.moveaxis(U@B,-1,0)
    return np.ascontiguousarray(scaled(U,den))
def tables(rows,beta,n,eps,err):
    y=R(3141593,10**6)*R(211,1500)
    assert 0<y<1 and sum((-1)**j*y**(2*j+1)/factorial(2*j+1) for j in range(5))**2 < cut
    assert R(314159,10**5)**2/100>R(9869580,S)
    assert R(3,10)**2-R(78,1000)**2 > R(2896,10000)**2
    assert 0<beta and 0<eps and 0<err
    for j in range(5):
        idx=(0,)*(3-j)+(1,)*j if j<4 else (0,0,0)
        U=prepare(rows,beta,n,j==4,idx,eps,err)
        print('tensor',j,'range',U.min(),U.max(),file=sys.stderr,flush=True)
        yield U

def main():
    with Path("Layers.csv").open() as fp:
        data=csv.reader(fp)
        assert next(data)==["a","b","c","weight","moment"]
        rows=[]
        for row in data:
            a,b,c,w,m=map(int,row)
            assert 0<=a<=b<=c<=K and w>0
            rows.append(((a,b,c),w,m))
    lean=Path("Upper102.lean").read_text(encoding="utf-8")
    parsed=re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),(-?\d+)⟩', lean)
    assert [(tuple(map(int,r[:3])),int(r[3]),int(r[4])) for r in parsed]==rows
    mass=R(sum(c for f,c,m in rows),D)
    assert mass==R(102845909811,D)
    n=103
    eps=R(1,1000)
    err=R(1,5000)
    beta=147288032
    assert "(147288032/1000000000)*(hits x - 108/103)" in Path("Layers.lean").read_text(encoding="utf-8")
    assert mass<=R(10285,100)<n*(1-err-eps)
    print("Frequency triples",len(rows),"F(0) =",mass,file=sys.stderr,flush=True)
    sys.stdout.buffer.write(Q().tobytes())
    for U in tables(rows,beta,n,eps,err):
        sys.stdout.buffer.write(U.tobytes(order="C"))

if __name__=="__main__": main()
