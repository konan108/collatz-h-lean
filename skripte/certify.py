"""
Ganzzahliges Zertifikat: keine positiven H-Zyklen mit m Wechseln B->A.
Nur Ganzzahlarithmetik (Python int), keine Gleitkommazahlen.

Fakten (fuer einen Zyklus, rotiert mit u_1 = globales Minimum = Start des 1. B-Blocks):
 (F1) P/Q = prod_r (1 + (1-(8/9)^j_r)/u_r) < (1+1/u_1)^m        [u_r >= u_1]
      => P*u_1^m < Q*(u_1+1)^m, und P > Q.
 (F2) 8^j_r | u_r+1                      => 8^j_r <= u_r+1
 (F3) y_r+1 = (9/8)^j_r (u_r+1)           => y_r <= floor(9^J (U+1) / 8^J) - 1
 (F4) 4^i_r | y_r                         => 4^i_r <= y_r
 (F5) u_{r+1} = (3/4)^{i_r} y_r, i_r >= 1  => u_{r+1} <= floor(3 y_r / 4)
 (F6) u_r = 8k-1 >= 7 fuer alle r.
Rhin (1987, Prop. S.160, (7)): |p ln2 - q ln3| >= p^(-13.3) fuer p = max(p,q) >= 2.
 Mit (F1): Lambda = ln(P/Q) < m/u_1 (da ln(1+t) < t) => u_1 < m/Lambda <= m*p^13.3 <= m*p^14.
"""
import sys, time
from fractions import Fraction as Fr

def ilog(base, x):          # max k >= 0 mit base^k <= x  (x >= 1)
    k, v = 0, base
    while v <= x: v *= base; k += 1
    return k

def chain(U1, m):
    """Ganzzahlige Kettenschranken ab U1 (obere Schranke fuer u_1).
       Liefert (J, I) oder None bei Abbruch."""
    J, I, U = [], [], U1
    for r in range(m):
        if U < 7: return None
        j = ilog(8, U + 1)
        if j < 1: return None
        Y = (9**j * (U + 1)) // 8**j - 1
        if Y < 4: return None
        i = ilog(4, Y)
        J.append(j); I.append(i)
        U = (3 * Y) // 4
    return J, I

def global_pmax(m):
    # p <= F(p) := 3*sum J + 2*sum I mit U1 = m*p^14 ; F monoton in p.
    # Iteration von oben: wenn echtes p <= p_n, dann p <= F(p) <= F(p_n) = p_{n+1}.
    p = 10**6
    assert sum(3*j+2*i for j,i in zip(*chain(m*p**14, m))) < p   # Startwert gueltig
    while True:
        J, I = chain(m * p**14, m)
        pn = 3*sum(J) + 2*sum(I)
        if pn >= p: return p
        p = pn

def U1_bound(P, Q, m):
    """groesstes u >= 7 mit P*u^m < Q*(u+1)^m, oder None."""
    if P <= Q: return None
    if not (P * 7**m < Q * 8**m): return None
    lo, hi = 7, (m * P) // (P - Q) + 1        # u_1 < m*P/(P-Q)
    # Bedingung gilt bei lo, gilt nicht mehr bei hi (pruefen, sonst hochsetzen)
    while P * hi**m < Q * (hi+1)**m: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if P * mid**m < Q * (mid+1)**m: lo = mid
        else: hi = mid
    return lo

def tuples(total, caps):
    if len(caps) == 1:
        if 1 <= total <= caps[0]: yield (total,)
        return
    rest_min = len(caps) - 1
    for t in range(1, min(caps[0], total - rest_min) + 1):
        for rest in tuples(total - t, caps[1:]): yield (t,) + rest

def H(n):
    if n % 4 == 0: return 3*n//4
    if n % 8 == 7: return (9*n+1)//8
    return None

def cycle_check(js, is_):
    S, T = Fr(1), Fr(0)
    for j, i in zip(js, is_):
        S, T = S*Fr(9,8)**j, (T+1)*Fr(9,8)**j - 1
        S, T = S*Fr(3,4)**i, T*Fr(3,4)**i
    if S == 1: return None
    u = T/(1-S)
    if u.denominator != 1 or u <= 0: return None
    w = int(u)
    for _ in range(sum(js)+sum(is_)):
        w = H(w)
        if w is None: return None
    return int(u) if w == int(u) else None

def run(m):
    t0 = time.time()
    pmax = global_pmax(m)
    pairs = words = 0; cycles = []
    for a in range(m, pmax//2 + 1):
        P_a = 4**a
        for b in range(m, (pmax - 2*a)//3 + 1):
            P = P_a * 8**b; Q = 3**a * 9**b      # P = 2^p, Q = 3^q
            if P <= Q: break                     # b weiter steigend -> Q/P waechst
            U1 = U1_bound(P, Q, m)
            if U1 is None: continue
            U1 = min(U1, m * (2*a+3*b)**14)      # Rhin-Schranke zusaetzlich
            ch = chain(U1, m)
            if ch is None: continue
            J, I = ch
            if b > sum(J) or a > sum(I): continue
            pairs += 1
            for js in tuples(b, J):
                for is_ in tuples(a, I):
                    words += 1
                    c = cycle_check(js, is_)
                    if c: cycles.append((js, is_, c))
    return dict(m=m, pmax=pmax, pairs=pairs, words=words, cycles=cycles, sec=round(time.time()-t0,1))

if __name__ == "__main__":
    for m in map(int, sys.argv[1:]):
        print(run(m), flush=True)
