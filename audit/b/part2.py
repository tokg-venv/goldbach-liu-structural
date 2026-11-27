"""audit/b/part2.py -- Hexagon identity (3) audit under the PAPER g_chi convention.

Hexagon (falsify/hexagon.txt, eq. (3)):
      <T_N v_g, v_f> = -B_N(b)/N,        f(u) = b(N u), b a bump on [3,10],
                                          g = 1 on [9/10,11/10], supp (4/5,6/5).
rig-r verified the ratio 1.181 (T=20) / 0.943 (T=40) / 1.00084 (T=80) using the
PROJECT g_chi (primitive mod 97).  Here we recompute the P-part with g_chi^paper.

Key structural fact: the D- and K-parts of <T_N v_g,v_f> do not contain g_chi at all,
so only the P-part can change:
   delta_lhs(T) = P_paper(T) - P_prim(T),
   P(T) = (2/phi) sum_chi [ sum_i A_chi(s_i) conj(vf_i) ][ sum_j conj(A_chi(z_j)) vg_j ] * dt^2,
   A_chi = g_chi/(1+s),  s over both boundary lines.
Hence ratio_new(T) = (lhs_old(T) + delta_lhs(T)) / rhs.

Riesz/Mellin predicts (T->inf)
   U_chi = sum_sigma int g_chi/(1+s) conj(vf) dt = P^f_chi,
   W_chi = conj(P^g_chi),
   P = (2/phi) sum_chi P^f_chi conj(P^g_chi),
where P^f_chi = N^{-1/2} sum_n Lambda(n) chi(n) f(n/N)  (paper: (n,N)=1; primitive: (n,97)=1).
"""
import sys, os, json, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "ref", "routeb"))
sys.path.insert(0, os.path.join(HERE, "ref", "misc"))
import ll_core as LC
import audit_lib as AA
from toperator import Op
import riesz_f as RF
import profiles as PR

N, P, alpha, beta, dt = 194, 97, 0.06, 0.125, 0.05

def arithmetic_polys(Ffun, gfun, CHI):
    """P^f_chi and P^g_chi for paper (n,N)=1) and primitive (n,97)=1) conventions."""
    Lam = AA.lam_upto(3 * N)
    ns = np.arange(1, 3 * N + 1)
    lam = Lam[1:]
    Pfd = np.zeros(len(CHI), complex); Pfp = np.zeros(len(CHI), complex)
    Pgd = np.zeros(len(CHI), complex); Pgp = np.zeros(len(CHI), complex)
    for n, l in zip(ns, lam):
        if l == 0: continue
        r = n % P
        if r == 0: continue
        chi = CHI[:, r - 1]
        fw = Ffun.f(np.array([n / N]))[0]
        gw = gfun.g(np.array([n / N]))[0]
        if fw != 0.0:
            Pfp += l * chi * fw
            if n % 2 == 1: Pfd += l * chi * fw
        if gw != 0.0:
            Pgp += l * chi * gw
            if n % 2 == 1: Pgd += l * chi * gw
    s = math.sqrt(N)
    return Pfd / s, Pfp / s, Pgd / s, Pgp / s

def Pval(A, vf, vg, phi):
    U = A @ np.conj(vf)
    W = np.conj(A) @ vg
    return float((2.0 / (phi - 1)) * np.real(np.sum(U * W)) * dt * dt)

def main():
    CHI, js = AA.chars()
    F = RF.FFun(N, 3.0, 10.0)
    P = PR.build_profiles()["S1"]
    Pfd, Pfp, Pgd, Pgp = arithmetic_polys(F, P, CHI)
    ph = AA.P - 1
    P_pred_paper = float((2.0 / ph) * np.real(np.sum(Pfp * np.conj(Pgp))))
    P_pred_prim = float((2.0 / ph) * np.real(np.sum(Pfp * np.conj(Pgp))))  # placeholder
    delta_f = Pfp - Pfd
    delta_g = Pgp - Pgd
    dP_analytic = float((2.0 / ph) * np.real(np.sum(Pfd * np.conj(Pgd) - Pfp * np.conj(Pgp))))
    rhs = -RF.B_N_F(N, F) / N
    old = {20.0: 0.02108687011542447, 40.0: 0.016839189362053565, 80.0: 0.017869001072998877}
    out = dict(
        rhs=rhs,
        B_N=float(RF.B_N_F(N, F)),
        arithmetic=dict(
            P_f_paper_maxabs=float(np.max(np.abs(Pfd))),
            P_g_paper_maxabs=float(np.max(np.abs(Pgd))),
            delta_f_maxabs=float(np.max(np.abs(delta_f))),
            delta_g_maxabs=float(np.max(np.abs(delta_g))),
            P_pred_paper_conv=float((2.0 / ph) * np.real(np.sum(Pfd * np.conj(Pgd)))),
            P_pred_primitive_conv=float((2.0 / ph) * np.real(np.sum(Pfp * np.conj(Pgp)))),
            delta_P_analytic_paper_minus_prim=dP_analytic,
            delta_f_by_char=[float(abs(x)) for x in delta_f[:6]],
        ),
        runs=[])
    print(json.dumps(out, indent=1), flush=True)
    for T in (20.0, 40.0, 80.0):
        t0 = time.time()
        op = Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
        s = op.s_grid()
        vf = RF.v_fun(F, s, N, alpha, beta, ngl=600)
        vg = PR.vg_of_s(P, s, N, alpha, beta, ngl=400)
        A_pr = (AA.g_prim_grid(s, CHI) / (1.0 + s)[:, None]).T          # (48, npts)
        E = (AA.e_chi_grid(0.5 + s, CHI) / (1.0 + s)[:, None]).T
        A_im = A_pr + E
        P_pr = Pval(A_pr, vf, vg, AA.P)
        P_im = Pval(A_im, vf, vg, AA.P)
        dP = P_im - P_pr
        lhs_old = old[T]
        row = dict(T=T, dt=dt, npts=len(s),
                   P_prim=P_pr, P_paper=P_im, delta_P=dP,
                   lhs_old=lhs_old, lhs_new=lhs_old + dP,
                   ratio_old=lhs_old / rhs, ratio_new=(lhs_old + dP) / rhs,
                   P_prim_vs_arith=P_pr - out["arithmetic"]["P_pred_primitive_conv"],
                   P_paper_vs_arith=P_im - out["arithmetic"]["P_pred_paper_conv"],
                   sec=time.time() - t0)
        out["runs"].append(row)
        print(json.dumps(row), flush=True)
        json.dump(out, open(os.path.join(HERE, "part2.json"), "w"), indent=1)
    print("DONE")

if __name__ == "__main__":
    main()
