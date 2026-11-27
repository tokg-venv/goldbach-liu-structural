# audit/a/diag_euler.py -- why the P-norm is insensitive to the Euler factor
import sys, os, math, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, ROOT)
import g_imprim as gi
import ll_core as lc

p = 97; N = 194; PHI = 96; beta = 0.125
CHI, js = lc.char_table(p)

def grid(alpha, T, dt=None):
    dt = alpha/2.0 if dt is None else dt
    ts = np.arange(-T, T+dt/2, dt)
    s = np.concatenate([alpha+1j*ts, beta+1j*ts])
    return ts, s, dt

def Gmat(s, h=None):
    Gp = gi.g_prim_grid(s, p, CHI)
    Ge = gi.e_chi_grid(s, CHI)
    w = (np.ones(len(s)) if h is None else np.conj(h))/(1.0+s)
    return Gp*w[None, :], Ge*w[None, :]

def quad_h(A, dt):
    """(2/phi) sum_chi | dt * sum_i A[chi,i] |^2  -- matches rig/s2 diag.py convention."""
    return float(2.0/PHI*np.sum(np.abs(dt*A.sum(axis=1))**2))

def normP(A, dt):
    return dt*(2.0/PHI)*float(np.linalg.eigvalsh(A.conj() @ A.T)[-1])

def dP_norm(Ap, Ae, dt, nch):
    """Exact operator 2-norm of dP = P_new - P_old  (rank <= 3*nch)."""
    W = np.vstack([Ap, Ae, Ae])
    Z = np.vstack([np.conj(Ae), np.conj(Ap), np.conj(Ae)])
    Uz, Sz, Vhz = np.linalg.svd(Z, full_matrices=False)
    Mm = (W.T @ Uz) * Sz[None, :]
    return dt*(2.0/PHI)*float(np.linalg.svd(Mm, compute_uv=False)[0])

print("### 1. reproduce rig/s2 diag.py (alpha=0.06, T=10, dt=0.03, h = wide Gaussian w0=1)")
ts, s, dt = grid(0.06, 10.0)
hn = np.exp(-(ts/1.0)**2); h = np.concatenate([hn, hn])
h = h/math.sqrt(dt*float(np.sum(np.abs(h)**2)))
Ap, Ae = Gmat(s, h)
Pp = quad_h(Ap, dt); Pn = quad_h(Ap+Ae, dt)
print(f"  P_prim = {Pp:.8f}   (rig/s2: 0.80728464)")
print(f"  P_paper= {Pn:.8f}   (rig/s2: 0.46944871)   ratio {Pn/Pp:.4f}")

print()
print("### 2. operator level, T=20, dt=alpha/2, same discrete operator as routeb")
print("alpha | ||P_prim|| ||P_euler|| ||P_paper|| ||dP||  ||dP||/||P|| | fixed-h ratio | dP on top dir")
rows = []
for alpha in (0.10, 0.08, 0.06, 0.04):
    ts, s, dt = grid(alpha, 20.0)
    Ap, Ae = Gmat(s)                       # operator matrices A = g/(1+s)
    n_prim = normP(Ap, dt); n_e = normP(Ae, dt); n_new = normP(Ap+Ae, dt)
    dP = dP_norm(Ap, Ae, dt, CHI.shape[0])
    hn = np.exp(-(ts/1.0)**2); h = np.concatenate([hn, hn])
    h = h/math.sqrt(dt*float(np.sum(np.abs(h)**2)))
    Apg, Aeg = Gmat(s, h)
    Pp_h = quad_h(Apg, dt); Pn_h = quad_h(Apg+Aeg, dt)
    # norm-carrying direction: top right singular vector of Ap
    U, Sv, Vh = np.linalg.svd(Ap, full_matrices=False)
    v = Vh[0]
    qo = dt*(2.0/PHI)*float(np.sum(np.abs(Ap @ np.conj(v))**2))
    qn = dt*(2.0/PHI)*float(np.sum(np.abs((Ap+Ae) @ np.conj(v))**2))
    rows.append(dict(alpha=alpha, normP_prim=n_prim, normP_euler=n_e, normP_paper=n_new,
                     dP_norm=dP, fixedh_prim=Pp_h, fixedh_paper=Pn_h,
                     qtop_prim=qo, qtop_paper=qn))
    print(f"{alpha:5.2f} | {n_prim:9.5f} {n_e:9.5f} {n_new:9.5f} | {dP:7.4f} {dP/n_prim:9.4f} | "
          f"{Pn_h/Pp_h:6.4f} | {qn/qo:9.6f}")
json.dump(rows, open(os.path.join(HERE,'diag_euler.json'),'w'), indent=1)
print("DIAG DONE")
