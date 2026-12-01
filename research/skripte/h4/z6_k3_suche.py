from itertools import product


def backward_word(x, h):
    blocks = []
    for i in range(h):
        l = 0
        while x % 3 == 0:
            x = 4 * (x // 3)
            l += 1
            if l > 3:
                return None
        if l == 0:
            return None
        k = 0
        while x % 9 == 8:
            x = (8*x - 1) // 9
            k += 1
            if i == h-1:  # linker Fensterrand
                break
            if k > 3:
                return None
        if k == 0:
            return None
        blocks.append("B"*k + "A"*l)
    return "".join(reversed(blocks))


def longest_repeat(w):
    for j in range(1, len(w)+1):
        windows = {w[i:i+j] for i in range(len(w)-j+1)}
        if len(windows) == len(w)-j+1:
            return j-1


def search(h, cap):
    best = [None, None]
    for runs in product(range(1, 4), repeat=2*h-1):
        v = "".join("B"*k + "A"*l for k, l in
                    zip(runs[::2], runs[1::2] + (1,)))
        d, m, n = 1, 1, 0
        for c in v:
            if c == "A":
                d, m, n = 4*d, 3*m, 3*n
            else:
                d, m, n = 8*d, 9*m, 9*n + d
        s = (-n * pow(m, -1, d)) % d
        limit = best[1][0] if best[1] else cap
        for l in (1, 2, 3):
            # Unmittelbare Vergangenheit B A^l
            mod = 3**(l+2)
            t = 3**l * ((-pow(4**l, -1, 9)) % 9)
            first = s + d * (((t-s) * pow(d, -1, mod)) % mod)
            for x in range(first, limit+1, d*mod):
                u = backward_word(x, h)
                if u is None:
                    continue
                R = longest_repeat(u+v)
                row = (x, R, u, v)
                if best[0] is None or x < best[0][0]:
                    best[0] = row
                if 2**R <= h**3 and (best[1] is None or x < best[1][0]):
                    best[1] = row
    return best



import sys, time
if __name__ == "__main__":
    h, cap = int(sys.argv[1]), int(float(sys.argv[2]))
    t = time.time()
    best = search(h, cap)
    print(f"h={h} cap={cap:.0e} Zeit={time.time()-t:.0f}s")
    print("ungefiltert:", best[0])
    print("gefiltert  :", best[1])
