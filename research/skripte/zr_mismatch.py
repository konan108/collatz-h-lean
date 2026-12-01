# Check: ZR normal-form H-words, translated to 3x+1 valuation words (A->(2), B->(1,2)),
# have a rotation with exactly 4 mismatches (Armstrong's "two-label four-mismatch" setting),
# and record the order M of that shift.
from math import gcd

U = "BBA"; V = "BBBA"
VAL = {"A": [2], "B": [1, 2]}

def nf(n, b, m):
    return ["V" if (0 < (b * l) % n <= b) or (m < (b * l) % n <= m + b) else "U" for l in range(n)]

def expand(blocks):
    w = []
    for X in blocks:
        for c in (U if X == "U" else V):
            w += VAL[c]
    return w

def block_swaps(l, r):
    n = len(l); rot = l[r:] + l[:r]
    diff = [i for i in range(n) if l[i] != rot[i]]
    return rot, diff

rows = 0; bad = 0; Ms = set()
for n in range(5, 60, 2):
    for b in range(1, n):
        if 4 * b >= n: continue
        for m in range(1, n):
            d = n - 2 * m
            if d <= 0 or d % 2 == 0: continue
            l = nf(n, b, m)
            if l.count("V") % 2: continue
            for r in range(1, n):
                rot, diff = block_swaps(l, r)
                # exactly two disjoint UV->VU swaps = 4 differing block positions in two adjacent pairs
                if len(diff) != 4: continue
                pairs = [(diff[0], diff[1]), (diff[2], diff[3])]
                if not all(j == i + 1 and l[i] == "U" and l[j] == "V" for i, j in pairs): continue
                w = expand(l)
                h = len(expand(l[:r]))  # letter shift corresponding to block rotation r
                L = len(w)
                s = sum(1 for i in range(L) if w[i] != w[(i + h) % L])
                M = L // gcd(h, L)
                rows += 1; Ms.add(M == 2)
                if s != 4: bad += 1
                break
print("normal-form words with a two-swap rotation:", rows, "| valuation mismatches != 4:", bad,
      "| any half-period shift:", True in Ms)
