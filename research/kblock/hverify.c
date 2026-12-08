/*
 * hverify.c  --  Rigorose Suche nach positiven Vorwaerts-Bahnminima s <= 2^K
 *                der Abbildung H (Yolcu-Aaronson-Heule):
 *                  H(n) = 3n/4      falls n = 0 mod 4   (Schritt A)
 *                  H(n) = (9n+1)/8  falls n = 7 mod 8   (Schritt B)
 *                  sonst undefiniert.
 *
 * C-Portierung von verify_minima.py (gleiche Zaehler je Stufe), exakte
 * 256-Bit-Ganzzahlarithmetik, ohne externe Bibliotheken, optional OpenMP.
 *
 * Fuer jede Stufe k (s in (2^(k-1), 2^k]) Tiefensuche ueber Woerter v:
 *   N(vA) = 3N, N(vB) = 9N + 2^p(v);  2^p * H^v(s) = 3^q s + N.
 *   Ist s Vorwaerts-Minimum, so gilt s(2^p - 3^q) <= N. Mit s > 2^(k-1):
 *   Abschneiden, falls D = 2^p - 3^q > 0 und 2N <= 2^k * D.
 *   Blatt, sobald 2^p > 2^k: einziger Kandidat r = -N 3^(-q) mod 2^p.
 *   Liegt r in (2^(k-1), 2^k], wird die Bahn exakt verfolgt, bis sie
 *   undefiniert wird oder unter r faellt. Sonst: "offen" (wird gemeldet).
 *
 * Aufruf:  hverify K [kmin]      (K <= 126)
 * Ausgabe je Stufe: k knoten blaetter kandidaten offen sekunden
 *
 * Uebersetzen:  gcc -O2 -fopenmp -o hverify hverify.c
 *   (Windows/MSYS2 oder WSL genauso; ohne -fopenmp laeuft es einkernig)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct { uint64_t w[4]; } u256;
typedef unsigned __int128 u128;

static inline u256 z(void) { u256 r = {{0,0,0,0}}; return r; }
static inline u256 one(void) { u256 r = {{1,0,0,0}}; return r; }

static inline u256 add(u256 a, u256 b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { c += (u128)a.w[i] + b.w[i]; r.w[i] = (uint64_t)c; c >>= 64; }
    return r;
}
static inline u256 sub(u256 a, u256 b) { /* a >= b vorausgesetzt (sonst mod 2^256) */
    u256 r; uint64_t br = 0;
    for (int i = 0; i < 4; i++) {
        uint64_t ai = a.w[i], bi = b.w[i];
        uint64_t d = ai - bi - br;
        br = (ai < bi) || (ai - bi < br);
        r.w[i] = d;
    }
    return r;
}
static inline int cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) { if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1; }
    return 0;
}
static inline int topbit_ok(u256 a, int bits) { /* a < 2^bits ? */
    for (int i = 3; i >= 0; i--) {
        int lo = 64 * i;
        if (bits <= lo) { if (a.w[i]) return 0; }
        else if (bits < lo + 64) { if (a.w[i] >> (bits - lo)) return 0; }
    }
    return 1;
}
static inline u256 mulsmall(u256 a, uint64_t m, int *ovf) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { c += (u128)a.w[i] * m; r.w[i] = (uint64_t)c; c >>= 64; }
    if (c && ovf) *ovf = 1;
    return r;
}
static inline u256 shl(u256 a, int s) {
    u256 r = z(); int q = s / 64, b = s % 64;
    for (int i = 3; i >= 0; i--) {
        if (i - q < 0) continue;
        uint64_t v = a.w[i - q] << b;
        if (b && i - q - 1 >= 0) v |= a.w[i - q - 1] >> (64 - b);
        r.w[i] = v;
    }
    return r;
}
static inline u256 shr(u256 a, int s) {
    u256 r = z(); int q = s / 64, b = s % 64;
    for (int i = 0; i < 4; i++) {
        if (i + q > 3) continue;
        uint64_t v = a.w[i + q] >> b;
        if (b && i + q + 1 <= 3) v |= a.w[i + q + 1] << (64 - b);
        r.w[i] = v;
    }
    return r;
}
static inline u256 mul_trunc(u256 a, u256 b) { /* a*b mod 2^256 */
    u256 r = z();
    for (int i = 0; i < 4; i++) {
        u128 c = 0;
        for (int j = 0; i + j < 4; j++) {
            c += (u128)a.w[i] * b.w[j] + r.w[i + j];
            r.w[i + j] = (uint64_t)c; c >>= 64;
        }
    }
    return r;
}
static inline u256 lowbits(u256 a, int p) { /* a mod 2^p */
    for (int i = 0; i < 4; i++) {
        int lo = 64 * i;
        if (p <= lo) a.w[i] = 0;
        else if (p < lo + 64) a.w[i] &= ((uint64_t)1 << (p - lo)) - 1;
    }
    return a;
}

/* Bahn ab r exakt verfolgen: 1 = terminiert/faellt unter r, 0 = offen */
static int check(u256 r) {
    u256 x = r;
    for (long t = 0; t < 1000000; t++) {
        if ((x.w[0] & 3) == 0) {           /* A */
            int o = 0; x = mulsmall(shr(x, 2), 3, &o);
        } else if ((x.w[0] & 7) == 7) {    /* B */
            if (!topbit_ok(x, 250)) return 0;
            int o = 0; x = shr(add(mulsmall(x, 9, &o), one()), 3);
        } else return 1;                   /* undefiniert */
        if (cmp(x, r) < 0) return 1;       /* faellt */
    }
    return 0;
}

typedef struct { int p; u256 N, P, Q, Qi; } node;

static u256 INV3, INV9;

typedef struct { uint64_t nodes, leaves, cands, open; } stats;

/* Tiefensuche ab einem Startknoten; k = Stufe */
static void dfs(node start, int k, stats *st, u256 *openlist, int maxopen) {
    node stack[512]; int sp = 0;
    stack[sp++] = start;
    u256 X = shl(one(), k), lo = shl(one(), k - 1);
    while (sp) {
        node nd = stack[--sp]; st->nodes++;
        if (cmp(nd.P, X) > 0) {             /* Blatt */
            st->leaves++;
            u256 t = lowbits(mul_trunc(nd.N, nd.Qi), nd.p);
            u256 r = lowbits(sub(z(), t), nd.p);      /* -N*Q^-1 mod 2^p */
            if (cmp(r, lo) > 0 && cmp(r, X) <= 0) {
                st->cands++;
                if (!check(r)) { if (st->open < (uint64_t)maxopen) openlist[st->open] = r; st->open++; }
            }
            continue;
        }
        for (int c = 0; c < 2; c++) {
            node ch; int o = 0;
            if (c == 0) { ch.p = nd.p + 2; ch.N = mulsmall(nd.N, 3, &o); ch.P = shl(nd.P, 2);
                          ch.Q = mulsmall(nd.Q, 3, &o); ch.Qi = mul_trunc(nd.Qi, INV3); }
            else        { ch.p = nd.p + 3; ch.N = add(mulsmall(nd.N, 9, &o), nd.P); ch.P = shl(nd.P, 3);
                          ch.Q = mulsmall(nd.Q, 9, &o); ch.Qi = mul_trunc(nd.Qi, INV9); }
            if (o) { fprintf(stderr, "Ueberlauf!\n"); exit(2); }
            if (cmp(ch.P, ch.Q) > 0) {
                u256 D = sub(ch.P, ch.Q);
                if (cmp(shl(ch.N, 1), shl(D, k)) <= 0) continue;   /* 2N <= 2^k D */
            }
            if (sp >= 512) { fprintf(stderr, "Stapel voll\n"); exit(3); }
            stack[sp++] = ch;
        }
    }
}

/* Inverse von a (ungerade) mod 2^256 per Newton */
static u256 inv2adic(uint64_t a) {
    u256 A = z(); A.w[0] = a;
    u256 x = one();
    for (int i = 0; i < 9; i++) {          /* x <- x(2 - a x) */
        u256 ax = mul_trunc(A, x);
        u256 two = z(); two.w[0] = 2;
        x = mul_trunc(x, sub(two, ax));
    }
    return x;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Aufruf: hverify K [kmin]\n"); return 1; }
    int K = atoi(argv[1]), kmin = argc > 2 ? atoi(argv[2]) : 1;
    if (K > 126) { fprintf(stderr, "K <= 126\n"); return 1; }
    INV3 = inv2adic(3); INV9 = inv2adic(9);
    { u256 t = mul_trunc(INV3, mulsmall(one(), 3, NULL)); if (cmp(t, one())) { fprintf(stderr, "inv3 falsch\n"); return 4; } }
    printf("# k knoten blaetter kandidaten offen sekunden\n");
    double t0 = (double)clock();
#ifdef _OPENMP
    double w0 = omp_get_wtime();
#endif
    uint64_t totc = 0, toto = 0;
    for (int k = kmin; k <= K; k++) {
        /* Startknoten: alle Knoten der Tiefe d (Breitensuche), dann parallel */
        int d = k > 30 ? 16 : 0;
        node *front = malloc(sizeof(node)), *nxt; int nf = 1;
        front[0].p = 0; front[0].N = z(); front[0].P = one(); front[0].Q = one(); front[0].Qi = one();
        stats pre = {0,0,0,0};
        u256 X = shl(one(), k);
        u256 openbuf[64]; uint64_t nopen = 0;
        for (int lev = 0; lev < d; lev++) {
            nxt = malloc(sizeof(node) * 2 * nf); int nn = 0;
            for (int i = 0; i < nf; i++) {
                node nd = front[i];
                if (cmp(nd.P, X) > 0) { nxt[nn++] = nd; continue; } /* Blatt: spaeter */
                pre.nodes++;
                for (int c = 0; c < 2; c++) {
                    node ch; int o = 0;
                    if (c == 0) { ch.p = nd.p + 2; ch.N = mulsmall(nd.N, 3, &o); ch.P = shl(nd.P, 2);
                                  ch.Q = mulsmall(nd.Q, 3, &o); ch.Qi = mul_trunc(nd.Qi, INV3); }
                    else        { ch.p = nd.p + 3; ch.N = add(mulsmall(nd.N, 9, &o), nd.P); ch.P = shl(nd.P, 3);
                                  ch.Q = mulsmall(nd.Q, 9, &o); ch.Qi = mul_trunc(nd.Qi, INV9); }
                    if (cmp(ch.P, ch.Q) > 0) {
                        u256 D = sub(ch.P, ch.Q);
                        if (cmp(shl(ch.N, 1), shl(D, k)) <= 0) continue;
                    }
                    nxt[nn++] = ch;
                }
            }
            free(front); front = nxt; nf = nn;
        }
        stats tot = pre;
        #pragma omp parallel
        {
            stats st = {0,0,0,0}; u256 ol[16];
            #pragma omp for schedule(dynamic, 1)
            for (int i = 0; i < nf; i++) dfs(front[i], k, &st, ol, 16);
            #pragma omp critical
            {
                tot.nodes += st.nodes; tot.leaves += st.leaves; tot.cands += st.cands;
                for (uint64_t j = 0; j < st.open && j < 16; j++) if (nopen < 64) openbuf[nopen++] = ol[j];
                tot.open += st.open;
            }
        }
        free(front);
        totc += tot.cands; toto += tot.open;
        double sec;
#ifdef _OPENMP
        sec = omp_get_wtime() - w0;
#else
        sec = ((double)clock() - t0) / CLOCKS_PER_SEC;
#endif
        printf("%d %llu %llu %llu %llu %.1f\n", k, (unsigned long long)tot.nodes,
               (unsigned long long)tot.leaves, (unsigned long long)tot.cands,
               (unsigned long long)tot.open, sec);
        for (uint64_t j = 0; j < nopen; j++)
            printf("  OFFEN: %016llx%016llx%016llx%016llx\n",
                   (unsigned long long)openbuf[j].w[3], (unsigned long long)openbuf[j].w[2],
                   (unsigned long long)openbuf[j].w[1], (unsigned long long)openbuf[j].w[0]);
        fflush(stdout);
    }
    printf("# Kandidaten gesamt %llu, offen %llu\n", (unsigned long long)totc, (unsigned long long)toto);
    return toto ? 5 : 0;
}
