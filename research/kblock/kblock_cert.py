#!/usr/bin/env python3
"""
kblock_cert.py -- Zertifikat: keine positiven H-Zyklen mit hoechstens K Bloecken.

Satz 1 (Blockschranke, siehe Paper): Hat ein positiver ganzzahliger H-Zyklus
k Bloecke B^{l_i}A^{j_i}, Minimum m und Parameter p = 2a+3b, q = a+2b,
delta = p ln2 - q ln3 > 0, so gilt
    (i)  (2^p - 3^q)(m+1) < k 2^p,  d.h.  m+1 < k/(1-e^(-delta)),
    (ii) p = c1*b + 2*delta/ln(4/3)  und  b <= S_k * log_8(m+1),
mit lam = ln(9/8)/ln 8, S_k = ((1+lam)^k - 1)/lam, c1 = 3 + 2 ln(9/8)/ln(4/3).

Annahmen:
  V(X):  kein positiver H-Zyklus hat Minimum m <= X   (hverify.c, X = 2^Kv)
  Rhin:  |p ln2 - q ln3| >= max(p,q)^(-13.3)  fuer p >= 2

Schluss: Aus V(X) folgt m > X, also 1-e^(-delta) < k/(X+1), delta winzig,
2 delta/ln(4/3) < 1. Es gibt eine beste untere Approximation q'/p' von
beta = log_3 2 (Naeherungs- oder Zwischenbruch) mit p' <= p, 0 < delta' <= delta.
Mit g(d) = k/(1-e^(-d)) (fallend in d) gilt
    p' < c1 S_k log_8(g(delta')) + 1   und   g(delta') > m+1 > X+1.
Das Skript prueft fuer jedes k <= K: keine beste untere Approximation erfuellt
beides. Fuer p' > P_k (Rhin-Kappung) ist die erste Bedingung unmoeglich.

Aufruf: python kblock_cert.py Kv [Kmax]
"""
import sys
from mpmath import mp, mpf, log, floor, ceil

mp.dps = 600
Kv = int(sys.argv[1]) if len(sys.argv) > 1 else 92
Kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
X = mpf(2) ** Kv

L2, L3 = log(2), log(3)
L8 = log(8)
lam = log(mpf(9) / 8) / L8
c1 = 3 + 2 * log(mpf(9) / 8) / log(mpf(4) / 3)
beta = L2 / L3                      # log_3 2

def S(k):
    return ((1 + lam) ** k - 1) / lam

def delta(p, q):
    return p * L2 - q * L3

# --- beste untere Approximationen q/p < beta (Nenner p) --------------------
def lower_best(Pcap):
    x = beta; a = []
    for _ in range(1000):
        t = int(floor(x)); a.append(t)
        x = 1 / (x - t)
    # Konvergenten h_n/k_n von beta
    hm, km = 1, 0           # h_{-1}, k_{-1}
    h, kk = a[0], 1         # h_0, k_0
    out = set()
    n = 0
    while kk <= Pcap:
        an1 = a[n + 1]
        # Zwischenbrueche (h_{n-1} + t h_n)/(k_{n-1} + t k_n), t = 1..a_{n+1}
        for t in range(1, an1 + 1):
            q, p = hm + t * h, km + t * kk
            if p > Pcap:
                break
            if q * L3 < p * L2 and q >= 0:   # q/p < beta  <=> delta > 0
                out.add((p, q))
        hm, km, h, kk = h, kk, an1 * h + hm, an1 * kk + km
        n += 1
    out.add((1, 0))
    return sorted(out)

# --- Selbsttest der Dominanz fuer kleine p -----------------------------------
def selftest(Pmax=20000):
    best = lower_best(Pmax)
    bp = sorted(best)
    # kleinste delta bis p: laufendes Minimum ueber best
    import bisect
    pre_min = []
    cur = None
    for p, q in bp:
        d = delta(p, q)
        cur = d if cur is None or d < cur else cur
        pre_min.append(cur)
    ps = [p for p, _ in bp]
    worst = None
    for p in range(1, Pmax + 1):
        q = int(floor(p * beta))
        if q * L3 >= p * L2:
            q -= 1
        d = delta(p, q)
        i = bisect.bisect_right(ps, p) - 1
        if pre_min[i] > d * (1 + mpf(10) ** -100):
            raise SystemExit(f"Dominanz verletzt bei p={p}")
    print(f"Selbsttest Dominanz bis p={Pmax}: ok ({len(best)} beste Approximationen)")

def rhin_cap(k):
    # groesstes p mit p < c1 S_k log8(k p^13.3 + 1) + 1 (monotone Iteration)
    p = mpf(10)
    for _ in range(200):
        # Rhin: delta >= p^-13.3, also g(delta) <= k/(1-exp(-p^-13.3)) < 2k p^13.3
        pn = c1 * S(k) * log(2 * k * p ** mpf('13.3')) / L8 + 1
        if abs(pn - p) < 1e-6:
            break
        p = pn
    return int(ceil(p)) + 1

def main():
    selftest()
    capK = rhin_cap(Kmax)
    best = lower_best(capK)
    print(f"Verifikationsgrenze X = 2^{Kv}; Rhin-Kappung fuer k={Kmax}: p <= {capK} "
          f"({len(best)} beste Approximationen)")
    lastok = 0
    crit = None
    for k in range(1, Kmax + 1):
        Pk = rhin_cap(k)
        bad = None; maxneed = mpf(0); arg = None
        Sk = S(k)
        for p, q in best:
            if p > Pk:
                break
            d = delta(p, q)
            g = k / (1 - mp.exp(-d))
            if p < c1 * Sk * log(g) / L8 + 1:
                need = g - 1
                if need > maxneed:
                    maxneed, arg = need, (p, q)
                if need > X:
                    bad = (p, q); break
        if bad:
            print(f"k={k}: NICHT ausgeschlossen, kritisches Paar p={bad[0]} (log2(m-Grenze)="
                  f"{mp.nstr(log(k/delta(*bad),2),6)})")
            break
        lastok = k
        crit = (maxneed, arg)
        if k <= 20 or k % 100 == 0:
            print(f"k={k}: ok, groesste noetige Grenze log2(m-Grenze) = "
                  f"{mp.nstr(log(maxneed,2),6) if maxneed>0 else '-'}, p_kappung={Pk}")
    print(f"ERGEBNIS: unter V(2^{Kv}) und Rhin keine positiven H-Zyklen mit k <= {lastok} Bloecken.")

if __name__ == '__main__':
    main()
