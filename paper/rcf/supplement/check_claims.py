#!/usr/bin/env python3
"""Checks the numerical facts of Sections 2, 4 and 5 listed in Section 9 of the manuscript.

Run: python3 check_claims.py      (pure integer arithmetic except where floats are printed)
Exit code 0 iff all assertions hold.
"""
import math
import random

random.seed(1)


def H(x):
    if x % 4 == 0:
        return 3 * x // 4
    if x % 8 == 7:
        return (9 * x + 1) // 8
    return None


def T(z):  # odd-accelerated Syracuse map, returns (T(z), e)
    n = 3 * z + 1
    e = (n & -n).bit_length() - 1
    return n >> e, e


# 1. Dictionary z = 6x + 1 (Section 2)
for x in range(1, 200000):
    if x % 8 == 7:
        z1, e1 = T(6 * x + 1)
        z2, e2 = T(z1)
        assert (e1, e2) == (1, 2) and z2 == 6 * H(x) + 1, x
    elif x % 4 == 0:
        z1, e1 = T(6 * x + 1)
        assert e1 == 2 and z1 == 6 * H(x) + 1, x


def circuit(x):
    u = 0
    while x % 8 == 7:
        x = (9 * x + 1) // 8
        u += 1
    v = 0
    while x % 4 == 0:
        x = 3 * x // 4
        v += 1
    if u == 0 or v == 0 or x % 8 != 7:
        return None
    return u, v, x


x = 15
while True:
    c = circuit(x)
    if c and 9 ** c[0] * 3 ** c[1] > 8 ** c[0] * 4 ** c[1]:
        break
    x += 24
assert x == 14847, x  # = Q^e_min(1) of rStation 190
print("dictionary ok; least rising single circuit from x = 15 mod 24:", x, circuit(x))


# 2. Residue class and trace equation (Lemma 5.1)
def realize(word):
    """least positive x following word (A=True, B=False); returns x, p, q."""
    P = Q = 0
    r = y0 = 0
    for a in word:
        m, e, target = (4, 2, 0) if a else (8, 3, 7)
        t0 = ((target - y0) * pow(pow(3, Q, m), -1, m)) % m
        r += t0 << P
        val = 3 ** Q * t0 + y0
        if a:
            y0, Q = 3 * val // 4, Q + 1
        else:
            y0, Q = (9 * val + 1) // 8, Q + 2
        P += e
    return (r if r > 0 else 1 << P), P, Q


for _ in range(3000):
    n = random.randint(1, 18)
    w = [False] + [random.random() < 0.45 for _ in range(n)]
    x0, p, q = realize(w)
    assert x0 <= 2 ** p
    x, terms, PP, QQ = x0, [], 0, 0
    for a in w:
        y = H(x)
        assert y is not None and ((a and x % 4 == 0) or (not a and x % 8 == 7))
        if not a:
            terms.append((PP, QQ))
            PP, QQ = PP + 3, QQ + 2
        else:
            PP, QQ = PP + 2, QQ + 1
        x = y
    lhs = 3 ** q * x0 + sum(2 ** P_ * 3 ** (q - Q_ - 2) for P_, Q_ in terms)
    assert lhs == 2 ** p * x, w
    # the next start of the residue class follows w as well
    x1 = x0 + 2 ** p
    for a in w:
        assert (a and x1 % 4 == 0) or (not a and x1 % 8 == 7)
        x1 = H(x1)
print("trace equation and residue classes ok (3000 random words)")

# 3. Threshold constants (Proposition 5.3)
l2 = math.log2(3)
theta = (2 * l2 - 3) / (2 - l2)
lam_star = 3 + 2 * theta
assert abs(theta - 0.40942) < 1e-5 and abs(lam_star - 3.81884) < 1e-5
print(f"theta = {theta:.6f}, 3 + 2 theta = {lam_star:.6f}")


# 4. Universal constant (Proposition 5.4)
def units_below(N):
    s, a = [], 1
    while a < N:
        b = a
        while b < N:
            s.append(b)
            b *= 3
        a *= 2
    return sorted(s)


assert 2 ** 8 - 1 == 3 ** 5 + 2 ** 2 * 3
assert 2 ** 24 - 1 == 3 ** 2 + 2 * 3 ** 11 + 2 ** 11 * 3 ** 5 + 2 ** 16 * 3 ** 5
kmin = {}
for g in range(1, 25):
    n = 2 ** g - 1
    U = units_below(n + 1)
    S = set(U)
    two = {u + v for i, u in enumerate(U) for v in U[i:] if u + v <= n}
    if n in S:
        kmin[g] = 1
    elif n in two:
        kmin[g] = 2
    elif any(n - u in two for u in U):
        kmin[g] = 3
    elif any(n - u - v in two for i, u in enumerate(U) for v in U[i:] if u + v < n):
        kmin[g] = 4
best = max(g / k for g, k in kmin.items())
assert best == 6 and kmin[24] == 4 and kmin[8] == 2 and kmin[2] == 1
print("least number of {2,3}-units summing to 2^g-1, g<=24:", kmin)
# chain: list 1, u_j 2^{24 s} (s < t) has sum 2^{24 t}, all rough parts 1
U4 = [3 ** 2, 2 * 3 ** 11, 2 ** 11 * 3 ** 5, 2 ** 16 * 3 ** 5]
for t in range(1, 6):
    L = [1] + [u << (24 * s) for s in range(t) for u in U4]
    Z = sum(L)
    assert Z == 2 ** (24 * t) and max(L) < Z and len(L) - 1 == 4 * t
print("chain lists: d - 1 = 4t terms gain 24t = 6(d-1) bits")

# 5. K0 (Lean def K0) and six_m_le_K0
K0 = lambda m, h: (143 * m * 53 ** h + 30 * 42 ** h - 1) // (30 * 42 ** h)
for h in range(1, 60):
    assert 180 * 42 ** h <= 143 * 53 ** h
    for m in (1, 5, 20, 64):
        assert K0(m, h) >= 6 * m
print("K0(m,h) for m = 20:", [K0(20, h) for h in (1, 2, 3, 4, 6, 8)])

# 6. constants used in Theorem 1 and Remark 4.3
alpha = math.log(3, 4)
assert 3 ** 5 < 2 ** 8 and 9 ** alpha <= 6
print(f"9^alpha = {9 ** alpha:.4f} <= 6;  e^0.46057 = {math.exp(0.46057):.7f}, log2 3 = {l2:.7f}")

# 7. plastic number heuristic (Section 5.4)
rho = 1.324717957244746
assert abs(rho ** 3 - rho - 1) < 1e-12
print(f"plastic number {rho}, 1 - log2(rho) = {1 - math.log2(rho):.4f}")
# 8. counting barrier (Remark 4.5)
f = theta / (1 + theta)
H2 = -f * math.log2(f) - (1 - f) * math.log2(1 - f)
ent_b = (1 + theta) * H2
ent_p = ent_b / lam_star
assert abs(ent_b - 1.2253) < 1e-3 and abs(ent_p - 0.3209) < 1e-3 and abs(lam_star / ent_b - 3.117) < 1e-2
print(f"entropy {ent_b:.4f} bits per B-term, {ent_p:.4f} per halving, threshold/entropy {lam_star/ent_b:.3f}")
print("ALL CHECKS PASSED")
