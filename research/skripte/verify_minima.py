"""Rigorose Suche nach positiven Vorwärts-Bahnminima s <= 2^K für H.
Für jede dyadische Stufe k (s in (2^(k-1), 2^k]) Tiefensuche über Wörter v mit
exakter Präfix-Pruning-Bedingung  s*(2^p - 3^q) <= N(v)  (folgt aus H^v(s) >= s),
mit s > 2^(k-1): 2*N > 2^k*(2^p-3^q).  Blatt, sobald 2^p > 2^k: einziger Kandidat
r = -N * 3^(-q) mod 2^p; liegt r in (2^(k-1), 2^k], wird die Bahn exakt verfolgt,
bis sie undefiniert wird oder unter r fällt.  Ausgabe: Kandidaten, die beides
nach STEPS Schritten nicht tun (müssten genauer geprüft werden)."""
import sys, time
def H(n):
    if n % 4 == 0: return 3*n//4
    if n % 8 == 7: return (9*n+1)//8
    return None
def check(r, steps=100000):
    x=r
    for t in range(steps):
        x=H(x)
        if x is None: return ('terminiert', t+1)
        if x < r: return ('faellt', t+1)
    return ('offen', steps)
def level(k):
    X=1<<k; lo=X>>1
    leaves=nodes=cands=0; bad=[]
    # Zustand: p, q, N (N(v) mit N(vA)=3N, N(vB)=9N+2^p), Pot 2^p, 3^q
    stack=[(0,0,0,1,1)]
    while stack:
        p,q,N,P,Q=stack.pop(); nodes+=1
        if P > X:
            leaves+=1
            r=(-N*pow(Q,-1,P))%P
            if lo < r <= X:
                cands+=1
                res=check(r)
                if res[0]=='offen': bad.append(r)
            continue
        for c in (0,1):  # 0 = A, 1 = B
            if c==0: p2,q2,N2,P2,Q2=p+2,q+1,3*N,P*4,Q*3
            else:    p2,q2,N2,P2,Q2=p+3,q+2,9*N+P,P*8,Q*9
            D=P2-Q2
            if D>0 and 2*N2 <= X*D:   # dann s <= N/D <= X/2: kein Minimum in Stufe k
                continue
            stack.append((p2,q2,N2,P2,Q2))
    return nodes,leaves,cands,bad
K=int(sys.argv[1]); t0=time.time(); tot=0
for k in range(1,K+1):
    nodes,leaves,cands,bad=level(k); tot+=cands
    if k%4==0 or bad: print(k,nodes,leaves,cands,bad,round(time.time()-t0,1),flush=True)
print("Kandidaten gesamt",tot,"Zeit",round(time.time()-t0,1))
