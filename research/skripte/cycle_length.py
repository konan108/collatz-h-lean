from mpmath import mp, mpf, log, floor, ceil
mp.dps=200
alpha=log(3)/log(2)
def cf(x,n):
    a=[];
    for _ in range(n):
        ai=int(floor(x)); a.append(ai); x=1/(x-ai)
    return a
A=cf(alpha,150)
# Konvergenten
P=[1,A[0]];Q=[0,1]
for ai in A[1:]:
    P.append(ai*P[-1]+P[-2]); Q.append(ai*Q[-1]+Q[-2])
P=P[1:];Q=Q[1:]
# beste obere Approximationen p/q > alpha: Konvergenten mit ungeradem Index (p/q>alpha) und Zwischenbrueche
ups=[]
for k in range(1,len(P)-1):
    if P[k]/mpf(Q[k])>alpha:
        # Zwischenbrueche zwischen k und k+2: (P[k]+t*P[k+1])/(Q[k]+t*Q[k+1]), t=0..A[k+2]
        for t in range(0, A[k+2] if k+2<len(A) else 1):
            ups.append((Q[k]+t*Q[k+1], P[k]+t*P[k+1]))
ups=sorted(set(ups))
def bound(X):
    c=(2-alpha)*mpf('1.7')/(9*X*log(2))
    best=None
    for i,(q,p) in enumerate(ups):
        th=p-q*alpha
        assert th>0
        L=max(q, th/c)
        if best is None or L<best: best=L
        if q> 10**60: break
    return best
for K in [48,60,68,76,80,88,92]:
    X=mpf(2)**K
    qmin=bound(X); nmin=qmin*(alpha-1)
    print(K, "q >=", mp.nstr(qmin,6), " Zykluslaenge n >=", mp.nstr(nmin,6))
