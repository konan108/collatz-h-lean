import math
from sympy import isprime, n_order, primerange
from cutoff_profile import profile
gc=math.log(2)/math.log(3); H=-(gc*math.log2(gc)+(1-gc)*math.log2(1-gc))
cands={'Mersenne':[2**t-1 for t in (5,7,13,17,19)],'Fermat':[17,257,65537]}
small3=[p for p in primerange(5,3*10**6) if n_order(3,p)<=20 and p>200]
cands['ord_p(3)<=20']=small3[:8]
# kleine |<2,3>|-Gruppe: p mit ord2 und ord3 beide klein
both=[p for p in primerange(200,2*10**6) if n_order(2,p)<=40 and n_order(3,p)<=40]
cands['ord2,ord3<=40']=both[:6]
for name,ps in cands.items():
    print(name)
    for p in ps:
        assert isprime(p)
        r=profile(p,gc,int(40*math.log2(p))); L=math.log2(p)
        print(f"   p={p:>8} ord2={n_order(2,p):>5} ord3={n_order(3,p):>5}  t(.75)/L={r[0.75]/L:.3f} t(.25)/L={r[0.25]/L:.3f} t(.05)/L={r[0.05]/L:.3f}")
