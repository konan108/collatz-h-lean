#!/usr/bin/env python3
"""Vorabmessung zum Forschungsauftrag P250-M3M4 (Stand 30.11.2026).

Shortcut-Abbildung T(x)=x/2 bzw. (3x+1)/2, Wort w der Laenge n=M*l, Gewicht k,
beta_w = sum_i 3^(k-1-i) 2^(sigma_i), Delta = 2^n - 3^k (Boehm-Sontacchi).
s(h) = #{t : w_t != w_{t+h}} (Indizes mod n). A = 2^l, B = 3^K.

Befehle:
  census M LMAX      Alle Woerter mit s(l)=4: Klassen, Rotationsreduktion, Faktortests
  orient LMAX        Orientierungskriterium der offenen Klassen (a<b vs. a>b)
  open LMAX          Offene Klassen direkt: Phi_M teilt beta? plus Identitaetspruefung
  nofactor LMAX      Woerter ohne zyklotomischen Faktor (M=3: k nicht 0 mod 3; M=4: k ungerade)
  valuation LMAX     Offene Klassen auf der Valuations-Uhr: minimale Fehlstellenzahl (Abgleich Armstrong)
  window252 M LMAX   Abdeckung durch rStation 252, Satz 1 (Fensterbedingung), auch bei anderen Skalen
  all                Standardlauf (census 3 7, census 4 6, orient 6, open 12, nofactor 6, valuation 8)

Nur Standardbibliothek. Laufzeit des Standardlaufs: wenige Minuten.
"""
import sys
from itertools import combinations
from collections import Counter

# ---------- Grundfunktionen ----------
def beta(w):
    k = sum(w); b = 0; i = 0
    for pos, x in enumerate(w):
        if x:
            b += 3 ** (k - 1 - i) * 2 ** pos; i += 1
    return b

def s(w, h):
    n = len(w); return sum(w[t] != w[(t + h) % n] for t in range(n))

def primitive(w):
    n = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, n) if n % d == 0)

def blocks(w, M, l):
    return [tuple(w[j * l:(j + 1) * l]) for j in range(M)]

def words_s4(M, l):
    """Alle Woerter der Laenge M*l mit s(l)=4, erzeugt blockweise."""
    masks = [(r, c) for r in range(5) for c in combinations(range(l), r)]
    def rec(bl, used):
        if len(bl) == M:
            last = sum(a != b for a, b in zip(bl[-1], bl[0]))
            if used + last == 4:
                yield sum(bl, [])
            return
        for r, c in masks:
            if used + r > 4: continue
            nb = list(bl[-1])
            for i in c: nb[i] ^= 1
            yield from rec(bl + [nb], used + r)
    for q0 in range(2 ** l):
        yield from rec([[(q0 >> i) & 1 for i in range(l)]], 0)

def is_eq_form(w, M, l):
    """M=3: uuv mit wt(u)=wt(v); M=4: uuvv mit wt(u)=wt(v) (zyklische Blockfolge)."""
    q = blocks(w, M, l)
    for r in range(M):
        z = [q[(r + i) % M] for i in range(M)]
        if M == 3 and z[0] == z[1] and z[0] != z[2] and sum(z[0]) == sum(z[2]): return True
        if M == 4 and z[0] == z[1] and z[2] == z[3] and z[0] != z[2] and sum(z[0]) == sum(z[2]): return True
    return False

def has_eq_rotation(w, M, l):
    return any(is_eq_form(w[r:] + w[:r], M, l) for r in range(len(w)))

# ---------- census ----------
def census(M, L):
    print(f"== census M={M}")
    for l in range(2, L + 1):
        st = Counter()
        for w in words_s4(M, l):
            if not primitive(w): st['nicht primitiv'] += 1; continue
            k = sum(w); A = 2 ** l; b = beta(w)
            if M == 3:
                if k % 3: st['k nicht = 0 mod 3 (kein Phi3-Faktor)'] += 1; continue
                B = 3 ** (k // 3); F = A * A + A * B + B * B
                red = has_eq_rotation(w, 3, l)
                st['auf uuv rotierbar (Familie 1)' if red else 'offen (Familie 2)'] += 1
                if b % F == 0: st['Phi3 teilt beta'] += 1
            else:
                if k % 2: st['k ungerade (kein Faktor)'] += 1; continue
                s2 = s(w, 2 * l)
                if s2 == 4: st['s(2l)=4: Paper 250 Satz 1'] += 1; continue
                st[f's(2l)={s2}'] += 1
                B = 3 ** (k // 4); F4 = A * A + B * B
                red = has_eq_rotation(w, 4, l)
                st['  davon auf gleichgew. uuvv rotierbar' if red else '  davon offen'] += 1
                if b % F4 == 0: st['Phi4=A^2+B^2 teilt beta'] += 1
                if b % (A + B) == 0: st['A+B teilt beta (wertlos)'] += 1
        print(f" l={l}: " + "; ".join(f"{k}: {v}" for k, v in st.items()))
        sys.stdout.flush()

# ---------- orient ----------
def orient(L):
    print("== orient: Treppe u,u+e_a,u+e_a+e_b (M=3) bzw. uuvv mit v=u+e_a+e_b (M=4)")
    for l in range(3, L + 1):
        st = Counter()
        for u0 in range(2 ** l):
            u = [(u0 >> i) & 1 for i in range(l)]
            for a in range(l):
                for b in range(l):
                    if a == b or u[a] or u[b]: continue
                    q1 = u[:]; q1[a] = 1; q2 = q1[:]; q2[b] = 1
                    o = 'a<b' if a < b else 'a>b'
                    st[('M3', o, 'reduziert' if has_eq_rotation(u + q1 + q2, 3, l) else 'offen')] += 1
                    st[('M4', o, 'reduziert' if has_eq_rotation(u + u + q2 + q2, 4, l) else 'offen')] += 1
        print(f" l={l}: {dict(st)}")

# ---------- open ----------
def open_classes(L):
    print("== open: offene Klassen in Normalform (Teilbarkeit rotationsinvariant)")
    for l in range(2, L + 1):
        A = 2 ** l; c3 = c4 = h3 = h4 = f3 = f4 = 0
        for u0 in range(2 ** l):
            u = [(u0 >> i) & 1 for i in range(l)]
            zeros = [i for i in range(l) if not u[i]]
            K = sum(u) + 1
            B = 3 ** K
            for a in zeros:
                for b in zeros:
                    if a == b: continue
                    q1 = u[:]; q1[a] = 1; q2 = q1[:]; q2[b] = 1
                    if a > b:   # M=3 offen: Gewichte K-1, K, K+1
                        F = A * A + A * B + B * B; c3 += 1
                        bw = beta(u + q1 + q2); h3 += bw % F == 0
                        om = A * pow(B, -1, F) % F            # omega = A/B mod Phi3
                        rhs = B * B * (3 * beta(u) + 3 * om * beta(q1) + om * om * beta(q2)) % F
                        f3 += (bw - rhs) % F != 0
                    if a < b:   # M=4 offen: uuvv, Gewichte K-1, K-1, K+1, K+1
                        F = A * A + B * B; c4 += 1
                        bw = beta(u + u + q2 + q2); h4 += bw % F == 0
                        i = A * pow(B, -1, F) % F             # i = A/B mod Phi4, i^2 = -1
                        rhs = pow(B, 3, F) * ((3 + 9 * i) * beta(u) - (3 + i) * beta(q2)) % F
                        f4 += (bw - rhs) % F != 0
        print(f" l={l}: M=3 offen {c3}, Phi3|beta: {h3}, Identitaet (V3) verletzt: {f3} | "
              f"M=4 offen {c4}, Phi4|beta: {h4}, Identitaet (V4) verletzt: {f4}")
        sys.stdout.flush()

# ---------- nofactor ----------
def _d(a, b): return sum(x != y for x, y in zip(a, b))

def nofactor(L):
    print("== nofactor: Woerter mit s(l)=4 ohne zyklotomischen Faktor von Delta")
    for l in range(2, L + 1):
        c3 = Counter(); c4 = Counter()
        for w in words_s4(3, l):
            if not primitive(w) or sum(w) % 3 == 0: continue
            typ = '?'
            for r in range(3 * l):
                q = blocks(w[r:] + w[:r], 3, l)
                for j in range(3):
                    a, b, c = q[j], q[(j + 1) % 3], q[(j + 2) % 3]
                    if a == b and abs(sum(a) - sum(c)) == 2: typ = 'uuv, v=u+-2 Flips'
                    elif typ == '?' and _d(a, b) == 1 and _d(b, c) == 1 and _d(c, a) == 2 and sum(a) == sum(c):
                        typ = 'Treppe u, u+e_a, u+e_a-e_b'
                if typ == 'uuv, v=u+-2 Flips': break
            c3[typ] += 1
        for w in words_s4(4, l):
            if primitive(w) and sum(w) % 2: c4[f's(2l)={s(w, 2 * l)}'] += 1
        print(f" l={l}: M=3 {dict(c3)} | M=4 k ungerade {dict(c4)}")

# ---------- valuation ----------
def val_word(w):
    n = len(w); ones = [i for i in range(n) if w[i]]
    return [((ones[(j + 1) % len(ones)] - ones[j]) % n) or n for j in range(len(ones))]

def min_val_mismatch(a):
    m = len(a)
    return min(sum(a[i] != a[(i + H) % m] for i in range(m)) for H in range(1, m))

def valuation(L):
    print("== valuation: offene Klassen, minimale Fehlstellenzahl des Valuationsworts ueber alle Rotationen")
    print("   (<=4: von Armstrong-Knoten zu <=4 Fehlstellen erfasst, bedingt auf EXT-1)")
    for l in range(3, L + 1):
        c3 = Counter(); c4 = Counter()
        for u0 in range(2 ** l):
            u = [(u0 >> i) & 1 for i in range(l)]
            z = [i for i in range(l) if not u[i]]
            for a in z:
                for b in z:
                    if a == b: continue
                    q1 = u[:]; q1[a] = 1; q2 = q1[:]; q2[b] = 1
                    if a > b: c3['<=4' if min_val_mismatch(val_word(u + q1 + q2)) <= 4 else '>4'] += 1
                    if a < b: c4['<=4' if min_val_mismatch(val_word(u + u + q2 + q2)) <= 4 else '>4'] += 1
        print(f" l={l}: M=3 offen {dict(c3)} | M=4 offen {dict(c4)}")

# ---------- window252 ----------
def window_ok(w, L, M):
    n = len(w); k = sum(w)
    if k % M or w == w[L:] + w[:L]: return False
    K = k // M; ww = w + w
    return all(K - 1 <= sum(ww[c:c + L]) <= K + 1 for c in range(n))

def window252(M, L):
    print(f"== window252 M={M}: rStation 252 Satz 1 auf Woerter mit s(l)=4")
    for l in range(2, L + 1):
        st = Counter()
        for w in words_s4(M, l):
            if not primitive(w): continue
            n = len(w)
            if sum(w) % M == 0:
                st['M|k: 252 greift' if window_ok(w, l, M) else 'M|k: 252 greift NICHT'] += 1
            else:
                sc = [Mp for Mp in range(2, n + 1) if n % Mp == 0 and window_ok(w, n // Mp, Mp)]
                st['M∤k: andere Skala ' + str(sc) if sc else 'M∤k: nicht erfasst'] += 1
        print(f" l={l}: {dict(st)}")
        sys.stdout.flush()

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if cmd == 'census': census(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == 'orient': orient(int(sys.argv[2]))
    elif cmd == 'open': open_classes(int(sys.argv[2]))
    elif cmd == 'nofactor': nofactor(int(sys.argv[2]))
    elif cmd == 'valuation': valuation(int(sys.argv[2]))
    elif cmd == 'window252': window252(int(sys.argv[2]), int(sys.argv[3]))
    else:
        census(3, 7); census(4, 6); orient(6); open_classes(12); nofactor(6); valuation(8)
