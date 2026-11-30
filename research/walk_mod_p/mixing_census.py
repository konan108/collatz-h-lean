"""Mischzeit des Walks x -> x/2 (W. 1-g), x -> (3x+1)/2 (W. g) auf Z/p, Start 0.
t_mix = erstes n mit TV(mu_n, uniform) <= 1/4."""
import numpy as np, math, sys, json
from sympy import primerange, n_order
def tmix(p, g, cap):
    y=np.arange(p)
    iA=(2*y)%p                       # A^{-1}(y)=2y
    iB=((2*y-1)*pow(3,-1,p))%p       # B^{-1}(y)=(2y-1)/3
    mu=np.zeros(p); mu[0]=1.0
    for n in range(1,cap+1):
        mu=(1-g)*mu[iA]+g*mu[iB]
        if 0.5*np.abs(mu-1.0/p).sum()<=0.25: return n
    return None
def h23(p):
    s={1}; fr=[1]
    while fr:
        nf=[]
        for x in fr:
            for m in (2,3):
                y=x*m%p
                if y not in s: s.add(y); nf.append(y)
        fr=nf
    return len(s)
g=math.log(2)/math.log(3)
rows=[]
for p in primerange(5,int(sys.argv[1])):
    cap=int(60*math.log2(p))+50
    t=tmix(p,g,cap)
    rows.append(dict(p=p,t=t,r=(t/math.log2(p) if t else None),o2=n_order(2,p),o3=n_order(3,p),h=h23(p)))
json.dump(rows,open('mixing_census.json','w'))
ok=[r for r in rows if r['t']]
print('Primzahlen',len(rows),'ohne Mischung bis Cap:',len(rows)-len(ok))
import statistics as st
rs=[r['r'] for r in ok]
print('t_mix/log2 p: min %.2f median %.2f max %.2f'%(min(rs),st.median(rs),max(rs)))
for lo,hi in ((5,100),(100,1000),(1000,3000),(3000,10000)):
    sub=[r['r'] for r in ok if lo<=r['p']<hi]
    if sub: print(f' p in [{lo},{hi}): median {st.median(sub):.2f}, 90%-Quantil {sorted(sub)[int(.9*len(sub))]:.2f}, max {max(sub):.2f}')
worst=sorted(ok,key=lambda r:-r['r'])[:12]
print('schlechteste:'); [print('  p=%d t=%d t/log2p=%.2f ord2=%d ord3=%d |<2,3>|=%d (p-1=%d)'%(r['p'],r['t'],r['r'],r['o2'],r['o3'],r['h'],r['p']-1)) for r in worst]
