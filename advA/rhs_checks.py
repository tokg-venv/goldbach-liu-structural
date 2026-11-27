"""advA/rhs_checks.py -- independent combinatorial checks of rig1 Theorem 6.1's RHS:
   (a) brute-force double sum (3.6) == explicit ell-sum (3.2/6.1)
   (b) saturation of ell ranges and Kmax (adding one extra term must not change result)
   (c) J(k) at the support boundary (integer b_f+b_g) and beyond
   (d) D-term condition: b_f<a_g => Theta_D = 0; overlapping supports => nonzero
"""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_adv as A

N = 194
CONFIGS = {
    "rig1_C1": (0.03, 0.20, 0.30, 2.60),
    "main":    (0.10, 0.40, 0.50, 2.50),
    "b201":    (0.20, 0.50, 0.60, 1.51),
    "b250":    (0.30, 0.60, 0.80, 1.90),
    "b300":    (0.30, 0.60, 1.00, 2.40),
    "b360":    (0.30, 0.60, 1.50, 3.00),
    "purenew": (0.03, 0.20, 1.20, 2.70),
}

def brute_P(f, g, N, Lam):
    """(3.6): (1/N) sum_{m,n} Lam(m)Lam(n)f(m/N)g(n/N)(1_{m=n mod N} - 1_{m=-n mod N})."""
    mmax = int(math.floor(f.b * N)); nmax = int(math.floor(g.b * N))
    tot = 0.0
    for m in range(1, mmax + 1):
        if Lam[m] == 0.0: continue
        fm = float(f.f(np.array([m / N]))[0])
        if fm == 0.0: continue
        for n in range(1, nmax + 1):
            if Lam[n] == 0.0: continue
            if (m - n) % N == 0:
                pass
            elif (m + n) % N == 0:
                pass
            else:
                continue
            gn = float(g.f(np.array([n / N]))[0])
            if gn == 0.0: continue
            sgn = 1.0 if (m - n) % N == 0 else -1.0
            tot += Lam[m] * Lam[n] * fm * gn * sgn / N
    return tot

def main():
    Lam = A.sieve_lam(int(3.1 * N) + 2000)
    print("=== RHS combinatorial checks (N=%d, alpha-independent) ===" % N, flush=True)
    for name, (af, bf, ag, bg) in CONFIGS.items():
        f = A.Bump(N, af, bf, m=14); g = A.Bump(N, ag, bg, m=14)
        r = A.rhs(f, g, N, Lam=Lam, return_parts=True)
        Pb = brute_P(f, g, N, Lam)
        rel1 = abs(Pb - r["TP"]) / max(abs(Pb), 1e-300)
        # saturation: add 5 extra ell to each branch and 3 extra k
        r2 = A.rhs(f, g, N, Lam=Lam, Kmax=r["Kmax"] + 3, return_parts=True)
        r3 = A.rhs(f, g, N, Lam=Lam, Lplus=r["Lplus"] + 5, Lminus=r["Lminus"] + 5,
                   Kmax=r["Kmax"] + 3, return_parts=True)
        # shorter by one: must change if the last term is nonzero
        r4 = A.rhs(f, g, N, Lam=Lam, Kmax=max(r["Kmax"] - 1, 0), return_parts=True)
        print("  %-9s bf+bg=%.2f Kmax=%d  brute-sum(3.6) rel=%.2e | wider: dTP=%.1e dTK=%.1e | K trunc-1: dTK=%.1e" %
              (name, bf + bg, r["Kmax"], rel1, r3["TP"] - r["TP"], r3["TK"] - r["TK"],
               r4["TK"] - r["TK"]), flush=True)
        print("        TP=%+.10e TK=%+.10e J=%s" %
              (r["TP"], r["TK"], {k: "%.3e" % v for k, v in r["part_k"].items()}), flush=True)
        # J at boundary and beyond
        js = {k: A.Jk(f, g, k) for k in range(1, r["Kmax"] + 3)}
        print("        J(k) k=1..%d: %s" % (r["Kmax"] + 2, {k: "%.3e" % v for k, v in js.items()}), flush=True)

    # (d) D-term exact condition
    print("=== D-term condition (4.1)/(4.2) ===", flush=True)
    for name, (af, bf, ag, bg) in [("disjoint", (0.10, 0.40, 0.50, 2.50)),
                                   ("overlap", (0.30, 0.80, 0.50, 1.20))]:
        f = A.Bump(N, af, bf, m=14); g = A.Bump(N, ag, bg, m=14)
        sm = 0.0
        for n in range(2, int(bf * N) + 1):
            if n >= len(Lam) or Lam[n] == 0.0: continue
            sm += Lam[n] ** 2 * float(f.f(np.array([n / N]))[0]) * float(g.f(np.array([n / N]))[0]) / N
        print("  %-6s Theta_D = %+.6e  (b_f=%.2f a_g=%.2f)" % (name, sm, bf, ag), flush=True)

if __name__ == "__main__":
    main()
