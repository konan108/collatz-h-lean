# Exact least positive starts r(V) of legal H-words V that begin with B, by 2-exponent p(V).
# Usage: python3 h_minima.py PMAX   (PMAX=60 takes about 15 s).  Output: p, r_min, log2(r_min)/p, (p-log2 r)/#B, #B, word.
# Zustand: x = 2^P t + r, y = 3^Q t + y0 (t >= 0 ganz).
import sys, math
PMAX=int(sys.argv[1]) if len(sys.argv)>1 else 40
best={}  # p -> (r, word, nB)
def step(P,Q,r,y0,ch):
    if ch=='A':
        m,e,target=4,2,0
    else:
        m,e,target=8,3,7
    inv=pow(3**Q % m, -1, m)
    t0=((target-y0)*inv) % m
    r2=r+(t0<<P); P2=P+e
    if ch=='A':
        Q2=Q+1; y2=3*(3**Q*t0+y0)//4
    else:
        Q2=Q+2; y2=(9*(3**Q*t0+y0)+1)//8
    return P2,Q2,r2,y2
sys.setrecursionlimit(10000)
def dfs(P,Q,r,y0,w,nB):
    rr=r if r>0 else (1<<P)
    if P not in best or rr<best[P][0]: best[P]=(rr,w,nB)
    for ch in 'AB':
        e=2 if ch=='A' else 3
        if P+e<=PMAX:
            P2,Q2,r2,y2=step(P,Q,r,y0,ch)
            dfs(P2,Q2,r2,y2,w+ch,nB+(ch=='B'))
P,Q,r,y0=step(0,0,0,0,'B')
dfs(P,Q,r,y0,'B',1)
for p in sorted(best):
    rr,w,nB=best[p]
    print(p, rr, f"{math.log2(rr)/p:.3f}", f"{(p-math.log2(rr))/nB:.3f}", nB, w)
