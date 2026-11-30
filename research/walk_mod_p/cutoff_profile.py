import numpy as np, math, sys
from sympy import primerange, prime, nextprime
def profile(p,g,cap,ths=(0.75,0.25,0.05)):
    y=np.arange(p); iA=(2*y)%p; iB=((2*y-1)*pow(3,-1,p))%p
    mu=np.zeros(p); mu[0]=1.0; res={}
    for n in range(1,cap+1):
        mu=(1-g)*mu[iA]+g*mu[iB]; tv=0.5*np.abs(mu-1.0/p).sum()
        for t in ths:
            if t not in res and tv<=t: res[t]=n
        if len(res)==len(ths): break
    return res
H=lambda g:-(g*math.log2(g)+(1-g)*math.log2(1-g))
gc=math.log(2)/math.log(3)
if __name__=="__main__":
     for g in (0.5,gc,0.8,0.9):
        print(f"gamma={g:.4f}  1/H={1/H(g):.3f}")
        for P in (1000,10**4,10**5,10**6,4*10**6):
            ps=[]; q=P
            for _ in range(6): q=nextprime(q+P//37); ps.append(q)
            out=[]
            for p in ps:
                r=profile(p,g,int(40*math.log2(p)))
                L=math.log2(p); out.append((r[0.75]/L,r[0.25]/L,r[0.05]/L))
            a=np.array(out).mean(0)
            print(f"   p~{P:>8}: t(.75)/log2p={a[0]:.3f}  t(.25)/log2p={a[1]:.3f}  t(.05)/log2p={a[2]:.3f}")
        sys.stdout.flush()
