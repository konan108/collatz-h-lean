# Falsifikationstest fuer das Vorzeichenlemma (Idee 1, ChatGPT-Ideenpapier Z6)
# Behauptung: Zyklus-Wort w = w1 w2 (gleiche Buchstabenzahlen je Zeile). Zerlegt man beide
# Zeilen in Spalten mit gleichem A/B-Gehalt und gilt in JEDER Spalte |E| < M + D, dann gibt es
# keinen Zyklus mit paarweise verschiedenen Zustaenden.  Wir suchen Gegenbeispiele.
# Abbildungen: A: x -> 3x/4 ; B: x -> (9x + c)/8  (c = 1 ist der echte H-Fall)
import sys, itertools
from math import gcd

def comp(a, b):                      # a danach b
    return (a[0]*b[0], a[1]*b[1], a[2]*b[0] + b[2]*a[1])

def ops(c):
    return {'A': (3, 4, 0), 'B': (9, 8, c)}

def total(word, O):
    t = (1, 1, 0)
    for ch in word: t = comp(t, O[ch])
    return t

def primitive(w):
    n = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, n) if n % d == 0) if n > 1 else True

def cycle_states(w, O):
    M, D, N = total(w, O)
    if D <= M: return None
    if N % (D - M): return None
    x = N // (D - M)
    if x <= 0: return None
    xs = [x]
    for ch in w:
        m, d, n = O[ch]
        y = m*x + n
        if y % d: return None
        x = y // d; xs.append(x)
    return xs if xs[-1] == xs[0] else None

def cuts(w1, w2):                    # Schnittstellen mit gleichem Praefixgehalt
    out = [0]
    for i in range(1, len(w1)+1):
        if w1[:i].count('A') == w2[:i].count('A'): out.append(i)
    return out

def columns_ok(w1, w2, O, cutlist):
    for a, b in zip(cutlist, cutlist[1:]):
        t1, t2 = total(w1[a:b], O), total(w2[a:b], O)
        M, D = t1[0], t1[1]
        E = t2[2] - t1[2]
        if abs(E) >= M + D: return False
    return True

def run(L, cs):
    stats = {}
    for c in cs:
        O = ops(c); found = ok = bad = 0
        for w1 in map(''.join, itertools.product('AB', repeat=L)):
            for w2 in map(''.join, itertools.product('AB', repeat=L)):
                if w1.count('A') != w2.count('A') or w1 == w2: continue
                w = w1 + w2
                if 'B' not in w or not primitive(w): continue
                xs = cycle_states(w, O)
                if xs is None: continue
                if len(set(xs[:-1])) != len(w): continue          # nur verschiedene Zustaende
                found += 1
                if columns_ok(w1, w2, O, cuts(w1, w2)):
                    ok += 1
                    print('GEGENBEISPIEL c=%d %s %s x0=%d' % (c, w1, w2, xs[0]))
                else: bad += 1
        stats[c] = (found, ok, bad)
        print('L=%d c=%d: Zyklen=%d, davon alle Spalten klein=%d, Lemma nicht anwendbar=%d' % (L, c, found, ok, bad), flush=True)
    return stats

if __name__ == '__main__':
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    cs = [int(x) for x in sys.argv[2:]] or [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]
    run(L, cs)
