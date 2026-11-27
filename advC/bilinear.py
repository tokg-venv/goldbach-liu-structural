"""advC/bilinear.py -- optional item 6 of task-61: direct evaluation of <T_N v_g, v_f>
with the EXPLICIT rig2 certified test pairs, using the operator matrix M built by advC/top.py.

Construction (identical in spirit to h7/direct_check.py, but nodes/coefficients are read
verbatim from the rig2 npz, which are the explicit dyadic data of the certified pair):
  f(u) = b(Nu),  psi_f(tau) = sqrt(u)(f/2 - u f')/(sqrt(2pi) w_H),  u = e^{-tau}/N
  g(u) = sqrt(u) psi(u), psi_g(tau) = -u^2 psi'(u)/(sqrt(2pi) w_H)
  h(sigma+it) = (1/sqrt(2pi)) int e^{sigma tau} psi(tau) e^{i tau t} dtau
  <T v_g, v_f> ~= x_g^H M x_f ,  M_ij = dt K(s_i, conj(s_j))
This is a *truncated* (finite T, finite dt, finite tau-grid) evaluation of the continuous
matrix element; the point is the ratio Q_direct / Q_identity and its trend in T.
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "advC"))
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s"), os.path.join(ROOT, "s", "c")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import numpy as np


def p1_eval(nodes, vals, x):
    if x < nodes[0] or x > nodes[-1]:
        return 0.0, 0.0
    j = min(max(int(np.searchsorted(nodes, x)) - 1, 0), len(nodes) - 2)
    h = nodes[j + 1] - nodes[j]
    t = (x - nodes[j]) / h
    return vals[j] * (1 - t) + vals[j + 1] * t, (vals[j + 1] - vals[j]) / h


def make_psi_f(nodes_b, vals, N, al, be, taus):
    out = np.zeros(len(taus))
    for i, tau in enumerate(taus):
        m = math.exp(-tau); u = m / N
        if m < nodes_b[0] or m > nodes_b[-1]:
            continue
        val, der = p1_eval(nodes_b, vals, m)
        V = math.sqrt(u) * (val / 2.0 - m * der)
        wH = math.exp(2 * al * tau) + math.exp(2 * be * tau)
        out[i] = V / (math.sqrt(2 * math.pi) * wH)
    return out


def make_psi_g(un, vals, N, al, be, taus):
    out = np.zeros(len(taus))
    for i, tau in enumerate(taus):
        u = math.exp(-tau) / N
        if u < un[0] or u > un[-1]:
            continue
        val, der = p1_eval(un, vals, u)
        V = -(u * u) * der
        wH = math.exp(2 * al * tau) + math.exp(2 * be * tau)
        out[i] = V / (math.sqrt(2 * math.pi) * wH)
    return out


def norm_psi(psi, taus, al, be):
    wH = np.exp(2 * al * taus) + np.exp(2 * be * taus)
    return float(np.trapezoid(np.abs(psi) ** 2 * wH, taus))


def hfun(psi, taus, sigma, ts):
    W = np.exp(sigma * taus) * psi
    dtau = taus[1] - taus[0]
    E = np.exp(1j * np.outer(ts, taus))
    return (E @ W) * dtau / math.sqrt(2 * math.pi)


def run(pairfile, mfile, tag):
    z = np.load(pairfile)
    N = int(z["N"]); bg = float(z["bg"]); ag = float(z["ag"])
    bn = z["nodes_bn"]; c = z["c"]; un = z["un"]; d = z["d"]
    Qid = float(z["Q"])
    al = 1.0 / math.log(N); be = 0.125
    Mz = np.load(mfile)
    M = Mz["M"]; ts = Mz["ts"]; T = float(ts[-1]); dt = float(Mz["ts"][1] - Mz["ts"][0])
    # tau grids
    tf = np.arange(-math.log(bn[-1]) - 0.5, -math.log(bn[0]) + 0.5, 0.01)
    tg = np.arange(-math.log(N * un[-1]) - 0.5, -math.log(N * un[0]) + 0.5, 0.01)
    psif = make_psi_f(bn, c, N, al, be, tf)
    psig = make_psi_g(un, d, N, al, be, tg)
    nf_tau = math.sqrt(norm_psi(psif, tf, al, be))
    ng_tau = math.sqrt(norm_psi(psig, tg, al, be))
    hf_a = hfun(psif, tf, al, ts); hf_b = hfun(psif, tf, be, ts)
    hg_a = hfun(psig, tg, al, ts); hg_b = hfun(psig, tg, be, ts)
    xf = np.concatenate([hf_a, hf_b]); xg = np.concatenate([hg_a, hg_b])
    nxf = float(np.linalg.norm(xf) * math.sqrt(dt))
    nxg = float(np.linalg.norm(xg) * math.sqrt(dt))
    n2f = float(np.linalg.norm(xf))
    n2g = float(np.linalg.norm(xg))
    bil = complex(np.vdot(xg, M @ xf))
    # <T v_g, v_f> ~= dt * xg^H M xf   (M_ij = dt*K_ij, two t-integrals -> dt^2)
    # ||v||_H ~= sqrt(dt)*||x||_2 (matched grid quadrature)  OR  nf_tau (continuous)
    Q_grid = abs(bil) / (n2f * n2g)          # Rayleigh quotient of the discrete M (<= ||M||)
    Q_cont = abs(dt * bil) / (nf_tau * ng_tau)   # continuous H-norms from tau-grid
    normM = float(np.abs(np.linalg.eigvalsh(0.5 * (M + M.conj().T))).max())
    out = dict(tag=tag, N=N, bg=bg, T=T, dt=dt, Q_identity=Qid,
               bil_abs=abs(bil), norm_M=normM,
               Q_direct_gridnorm=Q_grid, Q_direct_contnorm=Q_cont,
               Q_over_normM=Q_grid / normM,
               nf_tau=nf_tau, ng_tau=ng_tau,
               nf_grid=nxf, ng_grid=nxg,
               ratio_identity_over_direct_grid=Qid / Q_grid if Q_grid else None,
               ratio_identity_over_direct_cont=Qid / Q_cont if Q_cont else None)
    print(json.dumps(out, indent=1), flush=True)
    return out


if __name__ == "__main__":
    OUT = os.path.join(ROOT, "advC", "data")
    res = []
    combos = [("pair_bg250", 10.0, 0.1), ("pair_bg250", 20.0, 0.05), ("pair_bg250", 40.0, 0.1),
              ("pair_bg400", 10.0, 0.1), ("pair_bg400", 20.0, 0.05), ("pair_bg400", 40.0, 0.1)]
    for (p, T, dt) in combos:
        pf = os.path.join(ROOT, "rig2", "data", p + ".npz")
        mf = os.path.join(OUT, "M_N14002_T%g_dt%g.npz" % (T, dt))
        if not os.path.exists(mf):
            print("skip (missing %s)" % mf, flush=True); continue
        print("=" * 70, flush=True)
        print(p, "T=", T, "dt=", dt, flush=True)
        res.append(run(pf, mf, p + "_T%g_dt%g" % (T, dt)))
    with open(os.path.join(OUT, "bilinear.json"), "w") as f:
        json.dump(res, f, indent=1, ensure_ascii=False)
    print("saved advC/data/bilinear.json", flush=True)
