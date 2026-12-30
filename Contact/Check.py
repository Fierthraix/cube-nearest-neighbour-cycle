"""Rational certificate for the cycle moment relaxation, Python standard library."""
from fractions import Fraction as R
from math import factorial
from functools import lru_cache
from itertools import permutations, combinations_with_replacement
import csv
from pathlib import Path
if not __debug__: raise RuntimeError("Run with assertions enabled")
N=102
D=3*10**10
L=10**14
S=10**10
law={g:[] for g in "VMEUBJW"}
def read():
    with Path('Atoms.csv').open() as fp:
        rd=csv.reader(fp)
        assert next(rd)==['law','x','y','z','weight']
        for row in rd:
            g=row[0]
            x,y,z,w=map(int,row[1:])
            p=(x,y,z)
            assert w>0 and 0<=x<=y<=z
            if g in 'VM': assert 3*z<=5*D
            else: assert 3*z<=10*D
            r=x*x+y*y+z*z
            if g=='E': assert (D-3)**2<=r<=(D+3)**2
            if g=='U': assert r>D*D
            if g=='B': assert 4*r>3*D*D
            if g=='J': assert D*D<4*r<=4*D*D
            if g=='W': assert 2*r>D*D
            law[g].append((p,w))
    assert all(sum(w for p,w in group)==L for group in law.values())
    def moment(g):return R(sum(w*sum(t*t for t in p) for p,w in law[g]),D*D*L)
    rho2=(moment('V')-R(1,4))/moment('M')
    assert (1-R(1,10**9))**2<rho2<=1
    hits=N*R(sum(w*sum(150*t>211*D for t in p) for p,w in law['V']),L)
    assert hits<=108
    print("Atoms", {g:len(a) for g,a in law.items()}, "total layer mass",hits,flush=True)
    with Path('Modes.csv').open() as fp:
        rd=csv.reader(fp)
        assert next(rd)==['a','b','c']
        modes=[tuple(map(int,row)) for row in rd]
    assert all(0<=i<=j<=k and 0<i*i+j*j+k*k<=400 for i,j,k in modes)
    assert modes==[a for a in combinations_with_replacement(range(21),3) if 0<sum(i*i for i in a)<=400]
    with Path('Support102.csv').open() as fp:
        rd=csv.reader(fp);next(rd)
        old={tuple(map(int,row[:3])) for row in rd if int(row[3])>0}
    assert len(old)==297 and old<=(set(modes)|{(0,0,0)})
    return modes

def atan(x,n):
    return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n+1))
pi=R(314159265358979,10**14)
assert pi<16*atan(R(1,5),13)-4*atan(R(1,239),4)
assert 16*atan(R(1,5),14)-4*atan(R(1,239),5)<pi+R(1,10**14)
assert R(2)**22/factorial(22)<R(1,10**14)

@lru_cache(None)
def cosine(n,d):
    # Approximate cos(pi n/d) by folding to [0,pi/2].
    n%=2*d
    n=min(n,2*d-n)
    if 2*n>d:return -cosine(d-n,d)
    y=pi*n/d
    r=sum((-1)**i*y**(2*i)/factorial(2*i) for i in range(11))
    a=(r.numerator*S)//r.denominator
    assert abs(a)<=S
    return a

def table(g,half=False):
    return [(w,*[tuple(cosine(k*t,(10 if half else 5)*D) for k in range(21)) for t in p]) for p,w in law[g]]

def avg(tbl,f):
    i,j,k=f
    return R(sum(w*(x[i]*(y[j]*z[k]+y[k]*z[j])+x[j]*(y[i]*z[k]+y[k]*z[i])+x[k]*(y[i]*z[j]+y[j]*z[i])) for w,x,y,z in tbl),6*L*S**3)

def run():
    modes=read()
    tables=[table(g) for g in "VMEUBJW"]+[table('E',True)]
    minima=[R(1000)]*3
    err=R(16,1000000)
    for f in modes:
        x,y,e,u,b,j,t,h=[avg(tab,f) for tab in tables]
        a=1+2*e+(N-3)*u-N*x*x-err
        d=1+2*j+(N-3)*t-N*y*y-err
        c=abs(2*h+(N-2)*b-N*x*y)+err
        det=a*d-c*c
        assert a>0 and d>0 and det>0,(f,a,d,det)
        minima=[min(old,new) for old,new in zip(minima,[a,d,det])]
    print("Strict lower bounds in millionths for both diagonal entries and determinant",
        [(q.numerator*10**6)//q.denominator for q in minima])
    print("Verified PSD for",len(modes),"nonzero frequency triples plus the zero mode.")

if __name__=='__main__':run()
