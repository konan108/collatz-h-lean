# H4: explizite Wortfamilie (k_i,1,1) und exakter Ausschlusstest
import math
u = math.log(9/8)/math.log(4/3)
def build(t,b,a):
    """t Gruppen (k_i,1,1); B-Gesamtzahl b, A-Gesamtzahl a (>=3t)"""
    r=3*t
    longs=[(b-2*t)//t + (1 if i < (b-2*t)%t else 0) for i in range(t)]
    ks=[]
    for i in range(t): ks += [longs[i],1,1]
    ls=[a//r + (1 if i < a%r else 0) for i in range(r)]
    return ks,ls
def test(t,b,a,h=2):
    ks,ls=build(t,b,a); r=len(ks)
    K=min(ks[0::3])-1        # vorsichtig: ein Lauf weniger, wie im Papier
    p=2*a+3*b; q=a+2*b
    D=2**p; M=3**q
    if not (M<D): return None
    L=((3*K-1)*9)//16 if h==2 else int((3*K-1)*(0.75**h))
    if L<=0: return None
    return (r*D <= (D-M)*(2**L)), K, L
res=[]
bad=0
for t in list(range(2,41))+[60,80,100,150,200]:
    found=None
    for b in range(8*t, 40*t*t+500):
        a0=math.ceil(b*u)
        for j in range(0,4):
            a=a0+j
            if a<3*t: continue
            Lam=(a*math.log(4/3)-b*math.log(9/8))
            if not (1/t<Lam<2/t): continue
            r=test(t,b,a)
            if r and r[0]:
                found=(b,a,r[1],r[2],Lam); break
        if found: break
    res.append((t,found))
    print('t=%3d  r=%4d  ->'%(t,3*t), ('b=%d a=%d K=%d L=%d Lambda=%.4f'%found) if found else 'keine Parameter gefunden',flush=True)
# Zusatz: wie klein darf Lambda werden bei festem t? (nahe-kritisch)
print('--- nahe-kritische Parameter bei t=3: kleinstes Lambda, fuer das der Test noch greift')
t=3; best=None
for b in range(30,4000):
    for a in (math.ceil(b*u),):
        Lam=a*math.log(4/3)-b*math.log(9/8)
        if Lam<=0: continue
        r=test(t,b,a)
        if r and r[0] and (best is None or Lam<best[0]): best=(Lam,b,a,r[1],r[2])
print('kleinstes Lambda=%.3e bei b=%d a=%d K=%d L=%d'%best)
