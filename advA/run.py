"""advA/run.py -- independent LHS/RHS comparison for rig1's identity.

Modes:
  check    -- kernel-level checks (D convention vs LC.D_N_grid, K vs LC.K_N_beta, norms)
  quick    -- low resolution plumbing check, T=10,dt=0.1
  grid     -- production runs; symbols computed once per (T,dt)
"""
import sys, os, math, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_adv as A
import ll_core as LC
import scan2p as SC
from scipy.special import gamma as GAM

N = 194
alpha, beta = 0.06, 0.125

CONFIGS = {
    # name: (a_f, b_f, a_g, b_g)
    "main":   (0.10, 0.40, 0.50, 2.50),   # bf+bg=2.90, Ell+=2, Kmax=2 (ell=2 & k=2 active)
    "b201":   (0.20, 0.50, 0.60, 1.51),   # bf+bg=2.01, Kmax=2 (just above 2)
    "b250":   (0.30, 0.60, 0.80, 1.90),   # bf+bg=2.50, Kmax=2
    "b300":   (0.30, 0.60, 1.00, 2.40),   # bf+bg=3.00, Kmax=2, J(3)=0 exactly
    "b360":   (0.30, 0.60, 1.50, 3.00),   # bf+bg=3.60, Kmax=3  (tests k=3 and ell=3)
    "purenew":(0.03, 0.20, 1.20, 2.70),   # h6's config: bf+bg=2.90, RHS 100% new terms
}

def mk(name):
    a, b, ag, bg = CONFIGS[name]
    f = A.Bump(N, a, b, m=14); g = A.Bump(N, ag, bg, m=14)
    return f, g

def run_check():
    print("=== kernel checks ===", flush=True)
    # (1) D convention: SC.pieces_fast(w,N) vs LC.D_N_grid(w_arr,N) (direct N)
    rng = np.random.default_rng(7)
    ws = np.array([0.12 + 0.0j, 0.12 + 3.3j, 0.37 - 1.7j, 0.24 + 0.5j,
                   0.245 + 0.7j, 0.12 + 20.1j, 0.25 - 9.9j, 0.35 + 0.05j])
    ws = np.concatenate([ws, rng.uniform(0.12, 1.0, 20) + 1j * rng.uniform(-5, 5, 20)])
    t0 = time.time()
    Dlc = LC.D_N_grid(ws, N)          # direct N (mandated convention)
    Dsc = SC.pieces_fast(ws, N)[0]
    t1 = time.time()
    rel = np.max(np.abs(Dlc - Dsc)) / np.max(np.abs(Dlc))
    print("  [D] len=%d  max|LC.D_N_grid(w,N) - pieces_fast|/max|D| = %.3e  (%.1fs)" % (len(ws), rel, t1 - t0), flush=True)

    # (2) P kernel: my own g_chi (char table mod p + 2-local factor) vs SC.g_matrix
    p = N // 2
    CHI, js = LC.char_table(p)                    # odd chars mod p
    nch = len(js)
    ss = np.array([0.06 + 0.0j, 0.06 + 2.3j, 0.06 - 1.1j, 0.06 + 0.7j])
    gSC, phiN = SC.g_matrix(N, np.concatenate([ss, ss]))
    # my own: g_chi(s) = L'/L(u, chi_*) + chi_*(2) log2 2^-u/(1-chi_*(2)2^-u), u=1/2+s
    logt = None
    gg = np.zeros((len(ss), nch), dtype=np.complex128)
    for j in range(nch):
        gprim = np.array([LC.g_chi(s, p, CHI[j:j+1])[0] for s in ss])
        # chi_*(2): need discrete log of 2 mod p
        if logt is None:
            g0 = LC.primitive_root(p); logt = {}; x = 1
            for k in range(p - 1):
                logt[x] = k; x = (x * g0) % p
        jj = js[j]
        c2 = np.exp(2j * np.pi * jj * logt[2] / (p - 1))
        u = 0.5 + ss
        gg[:, j] = gprim + c2 * math.log(2.0) * 2.0 ** (-u) / (1.0 - c2 * 2.0 ** (-u))
    P1 = (2.0 / (p - 1)) * (gg @ gg.conj().T)
    g2 = gSC[:len(ss)]; P2 = (2.0 / (p - 1)) * (g2 @ g2.conj().T)
    print("  [P] max|P_mine - P_scan2p|/max|P| = %.3e" % (np.max(np.abs(P1 - P2)) / np.max(np.abs(P2))), flush=True)

    # (3) K kernel: my Gamma form vs paper Beta form (LC.K_N_beta) at sample points
    SN = LC.S_ser(N)
    errs = []
    for _ in range(4):
        s1 = 0.06 + 1j * rng.uniform(-3, 3); z1 = 0.125 + 1j * rng.uniform(-3, 3)
        w = s1 + z1
        Kmine = SN * N ** (-w) * LC.zeta_c(w) * LC.P_N(w, N) * (
            GAM(0.5 - s1) * GAM(w) / GAM(0.5 + z1)
            + GAM(0.5 - z1) * GAM(w) / GAM(0.5 + s1)
            - GAM(0.5 - s1) * GAM(0.5 - z1) / GAM(1 - w))
        Kref = LC.K_N_beta(s1, z1, SN, N)
        errs.append(abs(Kmine - Kref) / abs(Kref))
    print("  [K] Gamma-form vs Beta-form max rel = %.3e" % max(errs), flush=True)

    # (4) Riesz vector normalisation: ||v||^2 discrete sum vs Theorem 2.4 integral
    for name in ("main", "b300"):
        f, g = mk(name)
        ts = -30 + 0.01 * np.arange(6001)
        v = A.riesz_vec(f, N, alpha, beta, ts)
        disc = 0.01 * np.sum(np.abs(v) ** 2)
        cont = A.norm_tau(f, N, alpha, beta)
        print("  [v] %-8s ||v_f||^2 disc=%.10f cont=%.10f rel=%.2e" % (name, disc, cont, abs(disc - cont) / cont), flush=True)

def run_quick():
    print("=== quick plumbing check T=10 dt=0.1 ===", flush=True)
    T, dt = 10.0, 0.1
    P = A.prep_operator(N, alpha, beta, T, dt)
    Lam = A.sieve_lam(int(math.ceil(max(g.b for f, g in [mk(n) for n in CONFIGS]) * N)) + 10 * N + 10)
    for name in CONFIGS:
        f, g = mk(name)
        r = A.rhs(f, g, N, Lam=Lam, return_parts=True)
        ts = P["ts"]
        vf = A.riesz_vec(f, N, alpha, beta, ts)
        vg = A.riesz_vec(g, N, alpha, beta, ts)
        res = A.bilinear(vf, vg, P, return_parts=True)
        rel = (res["lhs"].real - r["rhs"]) / abs(r["rhs"]) if r["rhs"] != 0 else float("nan")
        print("  %-8s RHS=%+.9e LHS=%+.9e rel=%+.2e  TP=%+.6e TK=%+.6e [ell=%s k=%s]" %
              (name, r["rhs"], res["lhs"].real, rel, r["TP"], r["TK"],
               {k: round(v, 5) for k, v in r["part_ell"].items()},
               {k: round(v, 6) for k, v in r["part_k"].items()}), flush=True)

def run_grid():
    out = {}
    grids = [(20.0, 0.05), (40.0, 0.05), (40.0, 0.025), (60.0, 0.025)]
    names = list(CONFIGS.keys())
    npanel = 400
    if len(sys.argv) > 2:
        grids = []
        for spec in sys.argv[2].split(","):
            T_, dt_ = spec.split(":")
            grids.append((float(T_), float(dt_)))
    if len(sys.argv) > 3:
        names = sys.argv[3].split(",")
    if len(sys.argv) > 4:
        npanel = int(sys.argv[4])
    Lam = A.sieve_lam(int(math.ceil(3.1 * N)) + 10 * N + 10)
    for (T, dt) in grids:
        t0 = time.time()
        P = A.prep_operator(N, alpha, beta, T, dt)
        print("--- grid T=%.0f dt=%.4f M=%d prepared in %.1fs ---" % (T, dt, P["M"], time.time() - t0), flush=True)
        for name in names:
            f, g = mk(name)
            r = A.rhs(f, g, N, Lam=Lam, return_parts=True)
            ts = P["ts"]
            vf = A.riesz_vec(f, N, alpha, beta, ts, npanel=npanel)
            vg = A.riesz_vec(g, N, alpha, beta, ts, npanel=npanel)
            res = A.bilinear(vf, vg, P, return_parts=True)
            rel = (res["lhs"].real - r["rhs"]) / abs(r["rhs"])
            rec = dict(T=T, dt=dt, M=P["M"], rhs=r["rhs"], lhs=res["lhs"].real, rel=rel,
                       TP=r["TP"], TK=r["TK"], D=res["D"].real, K=res["K"].real,
                       P=res["P"].real, Kmax=r["Kmax"],
                       part_k={str(k): v for k, v in r["part_k"].items()},
                       part_ell={str(k): v for k, v in r["part_ell"].items()})
            out["%s|T%.0f|dt%.4f" % (name, T, dt)] = rec
            print("  %-8s Kmax=%d RHS=%+.9e LHS=%+.9e rel=%+.2e [P-TP=%.1e K+TK=%.1e D=%.1e] el[k=%s] J[k=%s]" %
                  (name, r["Kmax"], r["rhs"], res["lhs"].real, rel,
                   res["P"].real - r["TP"], res["K"].real + r["TK"], res["D"].real,
                   {k: round(v, 5) for k, v in r["part_ell"].items()},
                   {k: "%.2e" % v for k, v in r["part_k"].items()}), flush=True)
            json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data_grid.json"), "w"), indent=1)
    print("DONE", flush=True)

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "quick"
    if mode == "check": run_check()
    elif mode == "quick": run_quick()
    elif mode == "grid": run_grid()
