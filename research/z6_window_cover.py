#!/usr/bin/env python3
"""Issue #3: one-value cover by B-windows (Z6 plan, Section 3).

Conventions as in issue #3:
  w: cyclic H-word over {A, B}; a = #A, b = #B, p = 2a + 3b, q = a + 2b,
  Lambda = p ln2 - q ln3 > 0, s = 7, theta = 9 s Lambda / b, Y = 2 s / theta,
  K = floor(theta b / (2 - theta)), P = ceil(log2 Y).
  Necessary for a cycle: c > theta b / (2 - theta), c = #B-starts in [s, Y).
  Window at a B position: shortest proper cyclic forward window with
  2-exponent p(F) >= P; its legal residue r(F) mod 2^p(F).

Criteria computed for every word (all exact or interval-certified):
  H   harmonic prefilter     9 Lambda >= sum_{r<b} 1/(7+8r)
  R   run-mass bound          9 Lambda >= sum_runs S(m),  S(m) = sum_{j<m} 1/(9^j 8^(m-j) - 1)
      (B^m legal from x  <=>  8^m | x+1, so the j-th B of a run has x+1 = 9^j 8^(m-j) u, u >= 1)
  R+  context run-mass        as R, but u lies in the class u = 9^-m mod 4^k_next,
      u = 8^-m mod 3^k_prev (A-runs around the B-run), distinct runs of one class
      take distinct u (harmonic per class)
  W   window cover (issue)    C <= K, C = number of distinct small window residues

Exact integers for all residues; Lambda via mpmath interval arithmetic (iv, 80 digits).
A decision is reported as certified only if the interval does not straddle the threshold.

Usage:
  python3 z6_window_cover.py example
  python3 z6_window_cover.py longrun  [--bmax 400]
  python3 z6_window_cover.py search   [--samples 200000] [--seed 1]
  python3 z6_window_cover.py family   [--nmax 40]
  python3 z6_window_cover.py residues [--Pmax 60]
"""
import argparse
import math
import random
import sys
from fractions import Fraction
from functools import lru_cache

import mpmath as mp

iv = mp.iv
iv.dps = 80
S0 = 7  # unconditional lower bound for B-starts (x = 7 mod 8, x > 0)


class Uncertified(Exception):
    pass


# ---------------------------------------------------------------- H-steps


def step(v, c):
    """One H-step on value v with letter c; None if illegal."""
    if c == "A":
        return 3 * v // 4 if v % 4 == 0 else None
    return (9 * v + 1) // 8 if v % 8 == 7 else None


def run_word(x, w):
    v = x
    for c in w:
        v = step(v, c)
        if v is None:
            return None
    return v


def pexp(w):
    return sum(2 if c == "A" else 3 for c in w)


def window_residue(F):
    """Least x >= 0 such that F is legal from x; unique mod 2^p(F).

    Branch recursion: x is known mod 2^e after a prefix; the next letter fixes
    2 (A) or 3 (B) further bits because the coefficient 3^q(prefix) of x is odd.
    Each lift is checked by exact simulation."""
    x, e = 0, 0
    for i, c in enumerate(F):
        d = 2 if c == "A" else 3
        sols = []
        for j in range(1 << d):
            cand = x + (j << e)
            v = run_word(cand, F[:i])
            assert v is not None
            if step(v, c) is not None:
                sols.append(cand)
        assert len(sols) == 1, (F, i, sols)
        x, e = sols[0], e + d
    assert run_word(x, F) is not None
    return x, e


def residue_BtAk(t, k):
    """Closed form for F = B^t A^k: 9^t (x+1) = 8^t mod 8^t 4^k."""
    M = 4 ** k
    u = pow(9, -t, M) if M > 1 else 0
    if u == 0:
        u = M  # k = 0: x + 1 = 8^t
    return 8 ** t * u - 1


# ---------------------------------------------------------------- words


def runs(w):
    """Maximal cyclic runs as list of (letter, length), starting at a run start."""
    n = len(w)
    assert "A" in w and "B" in w
    i0 = next(i for i in range(n) if w[i] != w[i - 1])
    rot = w[i0:] + w[:i0]
    out, cur, ln = [], rot[0], 0
    for c in rot:
        if c == cur:
            ln += 1
        else:
            out.append((cur, ln))
            cur, ln = c, 1
    out.append((cur, ln))
    return out


def is_primitive(w):
    n = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, n) if n % d == 0)


def from_runs(rs):
    return "".join(c * m for c, m in rs)


# ---------------------------------------------------------------- certified reals


def lam_iv(a, b):
    p, q = 2 * a + 3 * b, a + 2 * b
    return p * iv.log(2) - q * iv.log(3)


def cmp_iv(x, y):
    """-1 if x < y, +1 if x > y (certified), else raise."""
    d = x - y
    if d.b < 0:
        return -1
    if d.a > 0:
        return 1
    raise Uncertified((x, y))


def floor_iv(x):
    lo, hi = math.floor(x.a), math.floor(x.b)
    if lo != hi:
        raise Uncertified(x)
    return int(lo)


def ceil_iv(x):
    lo, hi = math.ceil(x.a), math.ceil(x.b)
    if lo != hi:
        raise Uncertified(x)
    return int(lo)


def frac_iv(fr):
    return iv.mpf(fr.numerator) / fr.denominator


# ---------------------------------------------------------------- criteria


@lru_cache(maxsize=None)
def harmonic(b):
    return sum(Fraction(1, S0 + 8 * r) for r in range(b))


@lru_cache(maxsize=None)
def S_run(m, u=1):
    return sum(Fraction(1, 9 ** j * 8 ** (m - j) * u - 1) for j in range(m))


def run_contexts(w):
    """(k_prev, m, k_next) for every maximal B-run."""
    rs = runs(w)
    n = len(rs)
    out = []
    for i, (c, m) in enumerate(rs):
        if c == "B":
            out.append((rs[i - 1][1], m, rs[(i + 1) % n][1]))
    return out


def crt(r1, m1, r2, m2):
    # m1 power of 2 (or 1), m2 power of 3 (or 1)
    if m1 == 1:
        return r2 % m2, m2
    if m2 == 1:
        return r1 % m1, m1
    t = ((r2 - r1) * pow(m1, -1, m2)) % m2
    return (r1 + m1 * t) % (m1 * m2), m1 * m2


def context_mass(w):
    """R+: upper bound for sum_B 1/x from run contexts (exact Fraction)."""
    groups = {}
    for ctx in run_contexts(w):
        groups[ctx] = groups.get(ctx, 0) + 1
    tot = Fraction(0)
    for (kp, m, kn), N in groups.items():
        M2, M3 = 4 ** kn, 3 ** kp
        r2 = pow(9, -m, M2) if M2 > 1 else 0
        r3 = pow(8, -m, M3) if M3 > 1 else 0
        rho, M = crt(r2, M2, r3, M3)
        if rho == 0:
            rho = M
        for r in range(N):
            tot += S_run(m, rho + r * M)
    return tot


def windows(w, P):
    """Shortest proper cyclic forward window with p(F) >= P at every B position."""
    n = len(w)
    ww = w + w
    out = []
    for i, c in enumerate(w):
        if c != "B":
            continue
        e, L = 0, 0
        while e < P:
            e += 2 if ww[i + L] == "A" else 3
            L += 1
            if L >= n:
                break
        if e < P:  # would need the whole word: not a proper window
            out.append((i, None))
        else:
            out.append((i, ww[i:i + L]))
    return out


def analyse(w, want_windows=True):
    a, b = w.count("A"), w.count("B")
    p, q = 2 * a + 3 * b, a + 2 * b
    res = dict(word=w, a=a, b=b, p=p, q=q, n=a + b)
    if 2 ** p <= 3 ** q:
        res["status"] = "Lambda<=0"
        return res
    lam = lam_iv(a, b)
    nine_lam = 9 * lam
    theta = 9 * S0 * lam / b
    res["Lambda"] = float(lam.mid)
    res["theta"] = float(theta.mid)
    res["runpairs"] = sum(1 for c, _ in runs(w) if c == "B")
    res["primitive"] = is_primitive(w)
    # H, R, R+
    res["H_excl"] = cmp_iv(nine_lam, frac_iv(harmonic(b))) >= 0
    res["R_excl"] = cmp_iv(nine_lam, frac_iv(sum(S_run(m) for _, m, _ in run_contexts(w)))) >= 0
    res["Rplus_excl"] = cmp_iv(nine_lam, frac_iv(context_mass(w))) >= 0
    res["minB"] = min(m for _, m, _ in run_contexts(w))
    if cmp_iv(theta, iv.mpf(1)) >= 0:
        res["status"] = "theta>=1"
        return res
    Y = 2 * S0 / theta
    P = ceil_iv(iv.log(Y) / iv.log(2))
    K = floor_iv(theta * b / (2 - theta))
    res.update(Y=float(Y.mid), P=P, K=K, status="ok")
    if not want_windows:
        return res
    ws = windows(w, P)
    if any(F is None for _, F in ws):
        res["status"] = "no proper window"
        return res
    small, wins = {}, {}
    for i, F in ws:
        r, e = window_residue(F)
        wins[F] = (r, e)
        if r >= S0 and cmp_iv(iv.mpf(r), Y) < 0:
            small.setdefault(r, []).append((i, F))
    res["windows"] = wins
    res["small"] = small
    res["C"] = len(small)
    res["W_excl"] = len(small) <= K
    return res


# ---------------------------------------------------------------- commands


def cmd_example(_):
    w = "B" * 14 + "A" * 6 + "B" * 15 + "A" * 6
    r = analyse(w)
    print("w = B^14 A^6 B^15 A^6")
    for k in ("a", "b", "p", "q", "Lambda", "theta", "Y", "P", "K", "runpairs", "primitive"):
        print(f"  {k:9s} = {r[k]}")
    print("  windows (residue mod 2^e, branch recursion = closed form B^tA^k):")
    for F, (x, e) in sorted(r["windows"].items()):
        t, k = F.count("B"), F.count("A")
        cf = residue_BtAk(t, k)
        print(f"    {F:6s} r = {x:4d} mod 2^{e}   closed form {cf}   small: {S0 <= x < r['Y']}")
    print("  small values:", {v: [i for i, _ in L] for v, L in r["small"].items()})
    print(f"  C = {r['C']}  K = {r['K']}  ->  W excludes: {r['W_excl']}")
    print(f"  H excludes: {r['H_excl']}   R excludes: {r['R_excl']}   R+ excludes: {r['Rplus_excl']}")
    print(f"  harmonic sum = {float(harmonic(r['b'])):.6f}, 9 Lambda = {9 * r['Lambda']:.6f}")
    rm = sum(S_run(m) for _, m, _ in run_contexts(w))
    print(f"  run-mass sum = {float(rm):.3e}")
    # backward 3-adic check of the value 63
    print("  63 mod 9 =", 63 % 9, "(a B-start preceded by B has x = 8 mod 9)")
    print("  length a+b =", r["n"], "< 568: excluded by cycle_length_ge_568 anyway")


def longrun_word(a, b, P):
    """A long-run arrangement: R run pairs, B-runs >= ceil(P/3), A-runs >= ceil(P/2)."""
    tB, tA = -(-P // 3), -(-P // 2)
    R = min(b // tB, a // tA)
    if R < 1:
        return None
    Bs = [b // R + (1 if i < b % R else 0) for i in range(R)]
    As = [a // R + (1 if i < a % R else 0) for i in range(R)]
    if min(Bs) < tB or min(As) < tA:
        return None
    w = "".join("B" * x + "A" * y for x, y in zip(Bs, As))
    return w if is_primitive(w) else None


def cmd_longrun(args):
    """Theorem check: every long-run word with 0 < theta < 1 is excluded by R."""
    checked = excl = unc = 0
    worst = None
    for b in range(2, args.bmax + 1):
        for a in range(1, 2 * b):
            if 2 ** (2 * a + 3 * b) <= 3 ** (a + 2 * b):
                continue
            lam = lam_iv(a, b)
            theta = 63 * lam / b
            try:
                if cmp_iv(theta, iv.mpf(1)) >= 0:
                    break
                Y = 14 / theta
                P = ceil_iv(iv.log(Y) / iv.log(2))
            except Uncertified:
                unc += 1
                continue
            w = longrun_word(a, b, P)
            if w is None:
                continue
            checked += 1
            mass = sum(S_run(m) for _, m, _ in run_contexts(w))
            ok = cmp_iv(9 * lam, frac_iv(mass)) >= 0
            excl += ok
            ratio = float(mass) / float((9 * lam).mid)
            if worst is None or ratio > worst[0]:
                worst = (ratio, a, b, P)
    print(f"long-run words checked: {checked}, excluded by R: {excl}, uncertified: {unc}")
    print(f"largest ratio run-mass / 9 Lambda: {worst[0]:.4f} at a={worst[1]}, b={worst[2]}, P={worst[3]}")


def random_word(rng, nruns, bmax_run, amax_run):
    rs = []
    for _ in range(nruns):
        rs.append(("B", rng.randint(1, bmax_run)))
        rs.append(("A", rng.randint(1, amax_run)))
    return from_runs(rs)


def adjust_near_critical(rng, w):
    """Lengthen/shorten A-runs until Lambda is small positive (theta in (0,1))."""
    rs = runs(w)
    for _ in range(200):
        a = sum(m for c, m in rs if c == "A")
        b = sum(m for c, m in rs if c == "B")
        p, q = 2 * a + 3 * b, a + 2 * b
        lam = p * math.log(2) - q * math.log(3)
        if lam <= 0:
            i = rng.choice([i for i, (c, _) in enumerate(rs) if c == "A"])
            rs[i] = ("A", rs[i][1] + 1)
        elif 63 * lam / b >= 1:
            cand = [i for i, (c, m) in enumerate(rs) if c == "A" and m > 1]
            if not cand:
                return None
            i = rng.choice(cand)
            rs[i] = ("A", rs[i][1] - 1)
        else:
            return from_runs(rs)
    return None


def cmd_search(args):
    rng = random.Random(args.seed)
    seen = set()
    stats = dict(tested=0, K1=0, notHR=0, W=0, W_not_HR=0, W_not_HRRp=0, unc=0)
    hits = []
    for _ in range(args.samples):
        nr = rng.randint(5, 9)
        w = random_word(rng, nr, rng.choice([3, 4, 6, 9]), rng.choice([2, 3, 5, 8]))
        w = adjust_near_critical(rng, w)
        if w is None or w in seen or not is_primitive(w):
            continue
        seen.add(w)
        try:
            r = analyse(w)
        except Uncertified:
            stats["unc"] += 1
            continue
        if r.get("status") != "ok" or r["runpairs"] < 5:
            continue
        stats["tested"] += 1
        if r["K"] < 1:
            continue
        stats["K1"] += 1
        if r["H_excl"] or r["R_excl"]:
            continue
        stats["notHR"] += 1
        if r["W_excl"]:
            stats["W_not_HR"] += 1
            if not r["Rplus_excl"]:
                stats["W_not_HRRp"] += 1
            hits.append(r)
    print("search:", stats)
    hits.sort(key=lambda r: (r["Rplus_excl"], r["n"]))
    for r in hits[: args.show]:
        rl = " ".join(f"{c}{m}" for c, m in runs(r["word"]))
        print(f"  n={r['n']:3d} a={r['a']} b={r['b']} runpairs={r['runpairs']} K={r['K']} C={r['C']} "
              f"P={r['P']} theta={r['theta']:.4f} R+excl={r['Rplus_excl']}  {rl}")
        print(f"     small: {sorted(r['small'])}")


POOLS = {
    "mixed": ([1, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 10, 12], [1, 1, 2, 2, 3, 4]),
    "short": ([1, 2, 2, 3, 3, 3, 4], [1, 1, 1, 2]),
    "bal": ([2, 2, 3, 3, 3], [1, 1, 1, 1, 2]),
    "spiky": ([1, 1, 2, 9, 14, 20], [1, 1, 1, 2, 3]),
    "ones": ([1, 1, 1, 1, 1, 2, 3, 6, 10, 16, 24], [1, 1, 2, 3, 4, 5]),
}


def cmd_target(args):
    """Targeted search in the window K >= 1, not H, not R (short B-runs needed)."""
    rng = random.Random(args.seed)
    seen = set()
    stats = dict(sampled=0, window=0, tested=0, W=0, W_not_Rp=0, unc=0)
    hits = []
    Bpool = POOLS[args.pool][0]
    Apool = POOLS[args.pool][1]
    for _ in range(args.samples):
        R = rng.randint(args.rmin, args.rmax)
        rs = []
        for _ in range(R):
            rs.append(("B", rng.choice(Bpool)))
            rs.append(("A", rng.choice(Apool)))
        a = sum(m for c, m in rs if c == "A")
        b = sum(m for c, m in rs if c == "B")
        stats["sampled"] += 1
        lam = (2 * a + 3 * b) * math.log(2) - (a + 2 * b) * math.log(3)
        if lam <= 0:
            continue
        th = 63 * lam / b
        if th >= 1 or th * b / (2 - th) < 0.999 or 9 * lam >= float(harmonic(b)) * 1.001:
            continue
        w = from_runs(rs)
        if w in seen or not is_primitive(w):
            continue
        seen.add(w)
        stats["window"] += 1
        try:
            r = analyse(w)
        except Uncertified:
            stats["unc"] += 1
            continue
        if r.get("status") != "ok" or r["K"] < 1 or r["H_excl"] or r["R_excl"]:
            continue
        stats["tested"] += 1
        if not r["Rplus_excl"]:
            stats["notRp"] = stats.get("notRp", 0) + 1
            stats["notRp_maxrp"] = max(stats.get("notRp_maxrp", 0), r["runpairs"])
        if r["W_excl"]:
            stats["W"] += 1
            if not r["Rplus_excl"]:
                stats["W_not_Rp"] += 1
            hits.append(r)
    print("target:", stats)
    hits.sort(key=lambda r: (r["Rplus_excl"], -r["runpairs"], r["n"]))
    if args.dump:
        best = {}
        for r in hits:  # one witness per (C, length class): keep the longest
            key = r["C"]
            if key not in best or r["n"] > best[key]["n"]:
                best[key] = r
        with open(args.dump, "a") as f:
            for r in best.values():
                f.write(f"# seed={args.seed} pool={args.pool} R={args.rmin}..{args.rmax} "
                        f"n={r['n']} runpairs={r['runpairs']} K={r['K']} C={r['C']}\n{r['word']}\n")
    for r in hits[: args.show]:
        rl = " ".join(f"{c}{m}" for c, m in runs(r["word"]))
        print(f"  n={r['n']:3d} a={r['a']} b={r['b']} runpairs={r['runpairs']} K={r['K']} C={r['C']} "
              f"P={r['P']} theta={r['theta']:.4f} R+excl={r['Rplus_excl']}  {rl}")
        print(f"     small: { {v: sorted(set(F for _, F in L)) for v, L in r['small'].items()} }")


def cmd_verify(args):
    """Certificate for every word in a witness file."""
    for line in open(args.file):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        r = analyse(line)
        a, b = r["a"], r["b"]
        print(f"n={r['n']} a={a} b={b} runpairs={r['runpairs']} primitive={r['primitive']} "
              f"minB={r['minB']}  2^p > 3^q: {2 ** r['p'] > 3 ** r['q']}")
        print(f"  theta={r['theta']:.6f} Y={r['Y']:.3f} P={r['P']} K={r['K']} -> need c >= {r['K'] + 1}")
        for v, L in sorted(r["small"].items()):
            Fs = sorted(set(F for _, F in L))
            for F in Fs:
                x, e = r["windows"][F]
                assert x == v and run_word(v, F) is not None
            print(f"  small value {v:6d}: windows {Fs} (mod 2^{r['windows'][Fs[0]][1]}), positions {len(L)}")
        print(f"  C={r['C']}  W excludes: {r['W_excl']} | H: {r['H_excl']} R: {r['R_excl']} "
              f"R+: {r['Rplus_excl']} | length>=568 excludes: {r['n'] < 568}")


def cmd_classbound(_):
    """Family class C = {all A-runs of length 1, all B-runs of length 2 or 3}.

    Contexts: (1,2,1) -> u = 1 mod 12, (1,3,1) -> u = 5 mod 12. Hence
      sum_B 1/x <= F(N2,N3) = sum_{r<N2} S(2, 1+12r) + sum_{r<N3} S(3, 5+12r)
                <= S(2,1) + S(3,5) + (c2/12)(1+ln N2) + (c3/12)(1+ln N3),
    c_m = sum_j 1/(9^j 8^(m-j)), using 9^j 8^(m-j) u - 1 >= 9^j 8^(m-j) (u - 1/8^m) >= 9^j 8^(m-j) 12 r."""
    for (kp, m, kn), want in (((1, 2, 1), 1), ((1, 3, 1), 5)):
        rho, M = crt(pow(9, -m, 4 ** kn), 4 ** kn, pow(8, -m, 3 ** kp), 3 ** kp)
        assert (rho, M) == (want, 12), (rho, M)
    c2 = Fraction(1, 64) + Fraction(1, 72)
    c3 = Fraction(1, 512) + Fraction(1, 576) + Fraction(1, 648)
    const = S_run(2, 1) + S_run(3, 5) + (c2 + c3) / 12
    slope = (c2 + c3) / 12
    print(f"F(N2,N3) <= {float(const):.7f} + {float(slope):.7f} * ln(max(N2,N3))")
    # certified threshold: const + slope * ln N < 1/7
    lnN = (iv.mpf(1) / 7 - frac_iv(const)) / frac_iv(slope)
    print(f"F < 1/7 for ln N < {float(lnN.a):.4f}, i.e. N < {float(iv.exp(lnN).a):.4e}")
    # sanity: exact sums vs bound
    for N in (1, 10, 100, 1000, 10000):
        ex = sum(S_run(2, 1 + 12 * r) for r in range(N)) + sum(S_run(3, 5 + 12 * r) for r in range(N))
        bd = float(const) + float(slope) * math.log(N)
        print(f"  N={N:6d}: exact F = {float(ex):.6f}  <=  bound {bd:.6f}")


def sturmian(a, b):
    """Christoffel-type balanced cyclic word with a A's and b B's (lower mechanical)."""
    n = a + b
    return "".join("A" if ((i + 1) * a) // n - (i * a) // n else "B" for i in range(n))


def cmd_family(args):
    """Growth of K and C along near-critical balanced words (and perturbations)."""
    print(" b    a   runp  theta    K   P   C   W  H  R  R+")
    for b in range(10, args.nmax * 10 + 1, 7):
        a = math.ceil(b * math.log(4 / 3 * 0 + 9 / 8) / math.log(4 / 3))  # Lambda > 0 boundary
        while 2 ** (2 * a + 3 * b) <= 3 ** (a + 2 * b):
            a += 1
        for da in range(0, 3):
            w = sturmian(a + da, b)
            if not is_primitive(w):
                continue
            # perturb: swap one AB -> BA to leave the Christoffel class
            i = w.find("AB")
            w2 = w[:i] + "BA" + w[i + 2:]
            for tag, ww in (("chr", w), ("pert", w2)):
                try:
                    r = analyse(ww)
                except Uncertified:
                    print(b, a + da, tag, "uncertified")
                    continue
                if r.get("status") != "ok":
                    continue
                print(f"{r['b']:3d} {r['a']:4d} {r['runpairs']:5d} {r['theta']:.4f} {r['K']:3d} {r['P']:3d} "
                      f"{r['C']:3d}  {int(r['W_excl'])}  {int(r['H_excl'])}  {int(r['R_excl'])}  "
                      f"{int(r['Rplus_excl'])}  {tag}")


def cmd_residues(args):
    """Long-run window residues r_t(P) and how many are below 2^P (density data)."""
    print(" P  #t  #(r_t < 2^(P-1))  #(r_t < 2^P)  small t")
    for P in range(6, args.Pmax + 1):
        T = -(-P // 3)
        rs = []
        for t in range(1, T + 1):
            k = max(0, -(-(P - 3 * t) // 2))
            rs.append((t, residue_BtAk(t, k)))
        lo = [t for t, r in rs if r < 2 ** (P - 1)]
        hi = [t for t, r in rs if r < 2 ** P]
        print(f"{P:2d} {T:3d} {len(lo):6d} {len(hi):14d}   {hi}")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("example")
    s = sub.add_parser("longrun")
    s.add_argument("--bmax", type=int, default=400)
    s = sub.add_parser("search")
    s.add_argument("--samples", type=int, default=200000)
    s.add_argument("--seed", type=int, default=1)
    s.add_argument("--show", type=int, default=15)
    s = sub.add_parser("target")
    s.add_argument("--samples", type=int, default=2000000)
    s.add_argument("--seed", type=int, default=1)
    s.add_argument("--show", type=int, default=15)
    s.add_argument("--rmin", type=int, default=5)
    s.add_argument("--rmax", type=int, default=12)
    s.add_argument("--dump", default=None)
    s.add_argument("--pool", default="mixed", choices=["mixed", "short", "bal", "spiky", "ones"])
    s = sub.add_parser("verify")
    s.add_argument("file")
    sub.add_parser("classbound")
    s = sub.add_parser("family")
    s.add_argument("--nmax", type=int, default=40)
    s = sub.add_parser("residues")
    s.add_argument("--Pmax", type=int, default=60)
    args = ap.parse_args()
    {"example": cmd_example, "longrun": cmd_longrun, "search": cmd_search, "target": cmd_target, "verify": cmd_verify, "classbound": cmd_classbound,
     "family": cmd_family, "residues": cmd_residues}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
