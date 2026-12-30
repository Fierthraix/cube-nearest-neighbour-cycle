"""Write numerical approximations to the 87 points defined in Cube.lean.
The proof of equality uses a fixed point, not the rounded decimal file.
Run 'python3 Coordinates.py > Cube87.csv'. No external packages needed.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import re
getcontext().prec = 65

data = (Path(__file__).with_name('LoopData.lean')).read_text(encoding='utf-8')
p = [tuple(map(D,q)) for q in re.findall(r'\((\d+), (\d+), (\d+)\)', data.split('def p (i')[0])]
n = len(p)
assert n == 87
def minus(u,v):
    return tuple(a-b for a,b in zip(u,v))
def mul(t,v):
    return tuple(t*a for a in v)
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def sq(u):
    return dot(u,u)
def step(i):
    return (i+1)%n

e = [minus(p[step(i)],p[i]) for i in range(n)]
v = [mul(D('0.93') if i==31 else D(1),e[i]) for i in range(n)]
a = [2*dot(e[i],v[i]) for i in range(n)]
b = [2*dot(e[i],v[step(i)]) for i in range(n)]
t = [D(0)]*n
for _ in range(2000):
    g = [mul(t[i],v[i]) for i in range(n)]
    u = [(300150**2-sq(e[i])+b[i]*t[step(i)]-sq(minus(g[i],g[step(i)])))/a[i] for i in range(n)]
    assert max(map(abs,u)) <= D('0.0001')
    if max(abs(r-s) for r,s in zip(u,t))<D('1e-48'):
        break
    t=u
else:
    raise ArithmeticError('iteration failed')
q = [tuple((c+250)/1000500 for c in minus(p[i],g[i])) for i in range(n)]
assert max(abs(sq(minus(q[i],q[step(i)]))-D('.09')) for i in range(n))<D('1e-45')
assert all(0<c<1 for pt in q for c in pt)
assert min(sq(minus(q[i],q[j])) for i in range(n) for j in range(i) if i-j not in (1,n-1))>D('.09001')
print('index,x,y,z')
for i,pt in enumerate(q):
    print(i,*(format(c,'.25f') for c in pt),sep=',')

