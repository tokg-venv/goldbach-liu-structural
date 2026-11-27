"""certify/id3_check.py -- numerical check of Hexagon (3):  <T_N v_g, v_f> = -B_N(b)/N.
Uses route-b's discrete operator implementatation (validated independently) + our explicit v_f.
"""
import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,"routeb")); sys.path.insert(0, os.path.join(ROOT,"certify"))
import toperator as TO
import riesz_f as RF

def run(N=194, alpha=0.06, beta=0.125, T=20.0, dt=None, a0=3.0, a1=10.0):
    dt = dt or alpha/2.0
    op = TO.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
    op.A = op.A_matrix()
    s = op.s_grid(); t = op.t
    F = RF.FFun(N, a0, a1)
    G = RF.GFun()
    VF = RF.v_fun(F, s, N, alpha, beta, ngl=500)
    VG = RF.v_fun(G, s, N, alpha, beta, ngl=500)
    print("  |v_f|max=%.3e  |v_g|max=%.3e" % (np.abs(VF).max(), np.abs(VG).max()), flush=True)
    lhs_c = dt*np.sum(op.matvec(VG)*np.conj(VF))
    rhs = -RF.B_N_F(N, F)/N
    nf2 = RF.norm_formula(F, N, alpha, beta); ng2 = RF.norm_formula(G, N, alpha, beta)
    print("  N=%d T=%g dt=%g b=[%g,%g]" % (N,T,dt,a0,a1), flush=True)
    print("   <T v_g, v_f> = %+.10e %+.3ei   -B_N/N = %+.10e   ratio = %+.6f" % (lhs_c.real, lhs_c.imag, rhs, lhs_c.real/rhs), flush=True)
    print("   ||v_f|| = %.8f  ||v_g|| = %.8f   bound |B|/(N||vf||||vg||) = %.6f" % (math.sqrt(nf2), math.sqrt(ng2), abs(rhs)/math.sqrt(nf2*ng2)), flush=True)
    return dict(N=N,T=T,dt=dt,a0=a0,a1=a1, lhs=float(lhs_c.real), rhs=float(rhs), ratio=float(lhs_c.real/rhs),
                nf2=float(nf2), ng2=float(ng2))

if __name__ == "__main__":
    out=[]
    for T in (20.0, 40.0):
        out.append(run(T=T))
    json.dump(out, open(os.path.join(ROOT,"certify","id3_check.json"),"w"), indent=1)
    print("DONE")