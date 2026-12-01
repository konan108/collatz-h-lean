# Zellpaare gleichen Gehalts: Spaltenbedingung |E|<M+D  gegen  Bit-Praefixdifferenz max|h| (Paper 252: |h|<=1)
import itertools, spaltentest as s
O=s.ops(1); bits={'A':'10','B':'110'}
def hmax(c1,c2):
    b1=''.join(bits[x] for x in c1); b2=''.join(bits[x] for x in c2)
    h=m=0
    for x,y in zip(b1,b2):
        h+=int(x)-int(y); m=max(m,abs(h))
    return m
res={}
for L in range(2,11):
    for c1 in map(''.join,itertools.product('AB',repeat=L)):
        for c2 in map(''.join,itertools.product('AB',repeat=L)):
            if c1>=c2 or c1.count('A')!=c2.count('A'): continue
            t1,t2=s.total(c1,O),s.total(c2,O)
            ok=abs(t2[2]-t1[2])<t1[0]+t1[1]
            m=hmax(c1,c2); key=(ok,min(m,3)); res[key]=res.get(key,0)+1
            if ok and m>=2 and res[key]<=4: print('Spalte klein, aber h=%d:'%m,c1,c2)
print({('Spaltenbed. erfuellt' if k[0] else 'verletzt', 'max|h|=%s'%('>=3' if k[1]==3 else k[1])):v for k,v in sorted(res.items())})
