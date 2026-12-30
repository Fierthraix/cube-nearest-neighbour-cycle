"""Independent interval cross-check of the support and all Fourier moments.
Uses mpmath interval trig at 42 decimal digits. The main proof is Check.py.
"""
from mpmath import iv
from itertools import product,permutations
from collections import defaultdict
import csv
iv.dps=42
A=defaultdict(list)
with open('Atoms.csv') as fp:
    for row in csv.DictReader(fp):
        p=[iv.mpf(int(row[t]))/30000000000 for t in 'xyz']
        A[row['law']].append((int(row['weight']),p))
L=10**14
S=10**15
def second(g):
    return sum(w*sum(y*y for y in p) for w,p in A[g])/L
k=iv.sqrt((second('V')-iv.mpf(1)/4)/second('M'))
assert 0<k and k<=1
def make(g):
    out=[]
    for w,p in A['E' if g=='H' else g]:
        if g=='M': p=[t*k for t in p]
        if g in ['E','H']:
            v=iv.sqrt(sum(y*y for y in p))*(2 if g=='H' else 1)
            p=[t/v for t in p]
        def tab(t):
            c=iv.cos(iv.pi*t/5)
            a=[iv.mpf(1),c]
            while len(a)<21:a.append(2*c*a[-1]-a[-2])
            u=[int(float(y.mid)*S) for y in a]
            for val,b in zip(a,u):
                assert abs(val*S-b)<3 and abs(b)<=S
            return u
        out.append((w,[tab(t) for t in p]))
    assert sum(w for w,p in out)==L
    return out
groups=[make(g) for g in 'VMEUBJWH']
F=6*L*S**3
def coef(tbl,ks):
    return sum(w*p[0][i]*p[1][j]*p[2][k] for i,j,k in ks for w,p in tbl)
count=0
for a,b,c in product(range(21),repeat=3):
    if not (a<=b<=c and 0<a*a+b*b+c*c<=400): continue
    ks=list(permutations((a,b,c)))
    x,y,e,u,h,j,t,r=[coef(g,ks) for g in groups]
    # Product moment error < 9/10^15. A safety allowance of 10^-10
    # on each normalized covariance entry covers the propagated error.
    slack=F**2//10**10
    p=F*(F+2*e+99*u)-102*x*x-slack
    q=F*(F+2*j+99*t)-102*y*y-slack
    r=abs(F*(2*r+100*h)-102*x*y)+slack
    assert p>0 and q>0 and p*q>r*r
    count+=1
assert count==900
print("Interval cross-check passed for all 900 nonzero triples.")
