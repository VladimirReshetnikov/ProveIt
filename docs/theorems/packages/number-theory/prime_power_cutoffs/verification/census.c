/*
 * census.c -- integers that are NOT a prime plus a positive multiple of a prime k-th power.
 *
 *   n = p + m r^k,   p, r prime,  m >= 1.
 *
 * Modes
 *   sieve  k qmax limit   exact M_q = max over reduced classes a mod q^k of the least prime
 *                         p = a (mod q^k), for all primes q <= qmax (stops when all are known)
 *   cand   k q M          exceptions among n = B_q * t <= M with q not dividing n
 *                         (B_q = product of the primes below q)
 *   mult   k q            every n = B_q * t, q not dividing n, n <= F = ceil((phi(q^k) k log q)^2),
 *                         has a prime p < n with p = n (mod q^k)         (needs F < 2^63)
 *   search k q nmax       same test as cand with an arbitrary bound (used for lower bounds on E(k))
 *   brute  k N            all exceptions <= N by direct marking (independent method)
 *   classes k q           M_q again, class by class with Miller-Rabin instead of a sieve
 *
 * Build:  gcc -O2 -o census census.c -lm
 */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}
/* Deterministic Miller-Rabin with prime bases.  The least composite that is a strong
   pseudoprime to the first j primes is
     psi_5 = 2152302898747, psi_6 = 3474749660383, psi_7 = 341550071728321   (Jaeschke 1993),
     psi_12 = 318665857834031151167461 > 2^64                               (Sorenson-Webster 2017),
   so j = 5, 6, 7 bases decide n below these bounds and 12 bases decide every n < 2^64. */
static int is_prime(u64 n) {
    static const u64 small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    if (n < 1369) return 1;
    int nb = n < 2152302898747ULL ? 5 : n < 3474749660383ULL ? 6 : n < 341550071728321ULL ? 7 : 12;
    u64 d = n - 1;
    int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < nb; i++) {
        u64 a = small[i];
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

/* small primes */
#define PLIM 2100000
static uint32_t *primes;
static int nprimes;
static void init_primes(void) {
    uint8_t *c = calloc(PLIM + 1, 1);
    primes = malloc(sizeof(uint32_t) * 160000);
    for (uint32_t i = 2; i <= PLIM; i++) {
        if (!c[i]) {
            primes[nprimes++] = i;
            for (u64 j = (u64)i * i; j <= PLIM; j += i) c[j] = 1;
        }
    }
    free(c);
}
/* r^k, or 0 on overflow beyond 2^63 */
static u64 ipow(u64 r, int k) {
    u128 x = 1;
    for (int i = 0; i < k; i++) {
        x *= r;
        if (x >> 63) return 0;
    }
    return (u64)x;
}
static u64 primorial_below(u64 q) {
    u128 b = 1;
    for (int i = 0; i < nprimes && primes[i] < q; i++) {
        b *= primes[i];
        if (b >> 63) { fprintf(stderr, "primorial overflow\n"); exit(2); }
    }
    return (u64)b;
}

/* is n = p + m r^k ?  returns 1 and a witness (p, r) if so */
static int representable(u64 n, int k, u64 *wp, u64 *wr) {
    for (int i = 0; i < nprimes; i++) {
        u64 r = primes[i], rk = ipow(r, k);
        if (rk == 0 || rk >= n) return 0;
        if (n % r == 0) { /* the prime summand must be r itself */
            if ((n - r) % rk == 0) { *wp = r; *wr = r; return 1; }
            continue;
        }
        u64 p = n;
        while (p > rk + 1) {
            p -= rk;
            if (is_prime(p)) { *wp = p; *wr = r; return 1; }
        }
    }
    fprintf(stderr, "prime table too short\n");
    exit(2);
}

/* ---------------------------------------------------------------- sieve mode */
static void mode_sieve(int k, int qmax, u64 limit) {
    int nq = 0, q[64];
    u64 m[64], phi[64], cnt[64], M[64];
    uint8_t *seen[64];
    double inv[64];
    int active[64], nactive;
    for (int i = 0; i < nprimes && primes[i] <= (uint32_t)qmax; i++) {
        q[nq] = primes[i];
        m[nq] = ipow(primes[i], k);
        phi[nq] = m[nq] / primes[i] * (primes[i] - 1);
        seen[nq] = calloc(m[nq] / 8 + 1, 1);
        inv[nq] = 1.0 / (double)m[nq];
        cnt[nq] = 0;
        M[nq] = 0;
        active[nq] = 1;
        nq++;
    }
    nactive = nq;
#define FEED(P)                                                                  \
    do {                                                                         \
        u64 P_ = (P);                                                            \
        for (int i_ = 0; i_ < nq; i_++) {                                        \
            if (!active[i_] || P_ == (u64)q[i_]) continue;                       \
            u64 qd = (u64)((double)P_ * inv[i_]);                                \
            int64_t c_ = (int64_t)(P_ - qd * m[i_]);                             \
            if (c_ < 0) c_ += m[i_];                                             \
            else if ((u64)c_ >= m[i_]) c_ -= m[i_];                              \
            if (!(seen[i_][c_ >> 3] >> (c_ & 7) & 1)) {                          \
                seen[i_][c_ >> 3] |= (uint8_t)(1u << (c_ & 7));                  \
                if (++cnt[i_] == phi[i_]) { M[i_] = P_; active[i_] = 0; nactive--; } \
            }                                                                    \
        }                                                                        \
    } while (0)

    /* base primes up to sqrt(limit) */
    u64 root = (u64)sqrtl((long double)limit) + 2;
    uint8_t *c = calloc(root + 1, 1);
    u64 *bp = malloc(sizeof(u64) * (root / 2 + 10)), *nxt;
    int nb = 0;
    for (u64 i = 2; i <= root; i++) {
        if (!c[i]) {
            bp[nb++] = i;
            for (u64 j = i * i; j <= root; j += i) c[j] = 1;
        }
    }
    free(c);
    nxt = malloc(sizeof(u64) * nb);
    FEED(2);
    const u64 SEG = 1u << 20; /* odd numbers per segment */
    uint8_t *seg = malloc(SEG);
    /* odd number index t <-> value 2t+1 ; start with t = 1 (value 3) */
    for (int i = 1; i < nb; i++) nxt[i] = (bp[i] * bp[i] - 1) / 2;
    for (u64 lo = 0; nactive > 0 && 2 * lo + 1 <= limit; lo += SEG) {
        memset(seg, 0, SEG);
        for (int i = 1; i < nb; i++) {
            u64 p = bp[i], j = nxt[i];
            if (j >= lo + SEG) continue;
            for (; j < lo + SEG; j += p) seg[j - lo] = 1;
            nxt[i] = j;
        }
        for (u64 t = (lo == 0 ? 1 : 0); t < SEG && nactive > 0; t++) {
            if (!seg[t]) {
                u64 p = 2 * (lo + t) + 1;
                if (p > limit) break;
                FEED(p);
            }
        }
    }
    printf("# k=%d  exact maxima of least primes modulo q^k\n# q  q^k  phi  M_q  status\n", k);
    for (int i = 0; i < nq; i++)
        printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %s\n", q[i], m[i], phi[i], M[i],
               active[i] ? "INCOMPLETE" : "ok");
}

/* ------------------------------------------------------- cand / search modes */
static void mode_cand(int k, u64 q, u64 M, int verbose) {
    u64 B = primorial_below(q), count = 0, nexc = 0, largest = 0, wp, wr;
    for (u64 n = B; n <= M; n += B) {
        if (n % q == 0) continue;
        count++;
        if (!representable(n, k, &wp, &wr)) {
            nexc++;
            largest = n;
            if (verbose) printf("E %" PRIu64 "\n", n);
        }
        if (n > UINT64_MAX - B) break;
    }
    printf("# k=%d q=%" PRIu64 " B_q=%" PRIu64 " bound=%" PRIu64 " candidates=%" PRIu64
           " exceptions=%" PRIu64 " largest=%" PRIu64 "\n", k, q, B, M, count, nexc, largest);
}

/* ---------------------------------------------------------------- mult mode */
static void mode_mult(int k, u64 q) {
    u64 B = primorial_below(q), m = ipow(q, k);
    long double phi = (long double)(m / q) * (long double)(q - 1);
    long double f = phi * k * logl((long double)q);
    long double F = f * f * (1.0L + 1e-15L) + 2.0L;
    if (F >= 9.2e18L) { printf("# k=%d q=%" PRIu64 " bound exceeds 2^63: use the Python checker\n", k, q); return; }
    u64 Fi = (u64)ceill(F), count = 0, fail = 0, maxj = 0;
    for (u64 n = B; n <= Fi; n += B) {
        if (n % q == 0) continue;
        count++;
        u64 p = n, j = 0;
        int ok = 0;
        while (p > m + 1) {
            p -= m;
            j++;
            if (is_prime(p)) { ok = 1; break; }
        }
        if (!ok) { fail++; printf("FAIL %" PRIu64 "\n", n); }
        else if (j > maxj) maxj = j;
    }
    printf("# k=%d q=%" PRIu64 " q^k=%" PRIu64 " B_q=%" PRIu64 " F=%" PRIu64 " inputs=%" PRIu64
           " failures=%" PRIu64 " largest_multiplier=%" PRIu64 "\n", k, q, m, B, Fi, count, fail, maxj);
}

/* --------------------------------------------------------------- brute mode */
static void mode_brute(int k, u64 N) {
    uint8_t *isp = malloc(N + 1), *rep = calloc(N + 1, 1);
    memset(isp, 1, N + 1);
    isp[0] = isp[1] = 0;
    for (u64 i = 2; i * i <= N; i++)
        if (isp[i]) for (u64 j = i * i; j <= N; j += i) isp[j] = 0;
    for (int i = 0; i < nprimes; i++) {
        u64 r = primes[i], m = ipow(r, k);
        if (m == 0 || m >= N) break;
        uint8_t *seen = calloc(m, 1); /* seen[a]: a prime below the current n lies in class a */
        u64 a = 2 % m;
        for (u64 n = 2; n <= N; n++) {
            if (seen[a]) rep[n] = 1;
            if (isp[n]) seen[a] = 1;
            if (++a == m) a = 0;
        }
        free(seen);
    }
    u64 nexc = 0, largest = 0;
    for (u64 n = 1; n <= N; n++)
        if (!rep[n]) { nexc++; largest = n; printf("E %" PRIu64 "\n", n); }
    printf("# k=%d brute N=%" PRIu64 " exceptions=%" PRIu64 " largest=%" PRIu64 "\n", k, N, nexc, largest);
}

/* ------------------------------------------------------------- classes mode */
/* least prime in every reduced class modulo q^k, one class at a time (no sieve):
   an independent determination of M_q */
static void mode_classes(int k, u64 q) {
    u64 m = ipow(q, k), M = 0, arg = 0, tests = 0;
    for (u64 a = 1; a < m; a++) {
        if (a % q == 0) continue;
        u64 p = a;
        for (;; p += m) {
            tests++;
            if (is_prime(p)) break;
        }
        if (p > M) { M = p; arg = a; }
    }
    printf("# k=%d q=%" PRIu64 " q^k=%" PRIu64 " M_q=%" PRIu64 " class=%" PRIu64
           " primality_tests=%" PRIu64 "\n", k, q, m, M, arg, tests);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: see the header of census.c\n"); return 1; }
    init_primes();
    int k = atoi(argv[2]);
    if (!strcmp(argv[1], "sieve") && argc == 5) mode_sieve(k, atoi(argv[3]), strtoull(argv[4], 0, 10));
    else if (!strcmp(argv[1], "cand") && argc == 5) mode_cand(k, strtoull(argv[3], 0, 10), strtoull(argv[4], 0, 10), 1);
    else if (!strcmp(argv[1], "search") && argc == 5) mode_cand(k, strtoull(argv[3], 0, 10), strtoull(argv[4], 0, 10), 1);
    else if (!strcmp(argv[1], "mult") && argc == 4) mode_mult(k, strtoull(argv[3], 0, 10));
    else if (!strcmp(argv[1], "brute") && argc == 4) mode_brute(k, strtoull(argv[3], 0, 10));
    else if (!strcmp(argv[1], "classes") && argc == 4) mode_classes(k, strtoull(argv[3], 0, 10));
    else { fprintf(stderr, "bad arguments\n"); return 1; }
    return 0;
}
