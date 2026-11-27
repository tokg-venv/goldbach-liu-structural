"""
expA_band.py -- where does ||T_N|| live in frequency?  (N = 194, paper convention)

Band-limiting refers to f = h/(1+bar z): Q_Xi keeps the DFT modes with |xi| <= Xi on each line
(xi = frequency conjugate to t; H(n) lives at xi = log n).  Report's structure theorem:
for Xi < log(N/2), Q T Q = - Q K Q exactly.
Also reports the spectrum ends of the explicit operator D+K (zeta, Gamma, Euler products only).
"""
import sys, os, json, math, time, numpy as np
from scipy.linalg import eigvalsh
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ll_op as O

N = 194
logN = math.log(N)
loghalf = math.log(N / 2)
HERE = os.path.dirname(os.path.abspath(__file__))


def mode_table(nt):
    k = np.abs(np.fft.fftfreq(nt) * nt)
    return np.fft.fft(np.eye(nt), axis=0) / math.sqrt(nt), k


def basis(nt, Fm, k, kmax):
    keep = np.where(k <= kmax + 1e-9)[0]
    n = 2 * nt
    B = np.zeros((n, 2 * len(keep)), dtype=np.complex128)
    B[:nt, :len(keep)] = Fm[:, keep]
    B[nt:, len(keep):] = Fm[:, keep]
    return B


def ends(M, B=None):
    if B is None:
        n = M.shape[0]
        a = eigvalsh(M, subset_by_index=[n - 1, n - 1])[0]
        b = eigvalsh(M, subset_by_index=[0, 0])[0]
        return float(a), float(b)
    ev = eigvalsh(B.conj().T @ M @ B)
    return float(ev[-1]), float(ev[0])


def run(alpha, T=20.0, out=None, full_T=True):
    r = O.build(N, alpha, beta=0.125, T=T)
    nt, dt, ts = r['nt'], r['dt'], r['ts']
    P, D, K, E = r['P'], r['D'], r['K'], r['E']
    DK = D + K
    res = dict(N=N, alpha=alpha, T=T, dt=dt, nt=nt)
    summ = {}
    for name, M in dict(P=P, D=D, K=K, DK=DK, T=E).items():
        hi, lo = ends(M)
        x = dict(lmax=hi, lmin=lo, tr=float(np.trace(M).real), fro2=float((np.abs(M) ** 2).sum()))
        if name in ('T', 'DK') and M.shape[0] <= 2700:
            ev = eigvalsh(M)
            x.update(npos=int((ev > 1e-8).sum()), nneg=int((ev < -1e-8).sum()))
            if name == 'T':
                evT = ev
        summ[name] = x
    res['summary'] = summ

    Fm, k = mode_table(nt)
    Bfull = basis(nt, Fm, k, nt / 2)
    rows = []
    for Xi in [0.5, 1, 2, 3, 4, 4.5, 4.574, 5, 6, 8, 10, 12, 15, 20, 30, 1e9]:
        kmax = nt / 2 if Xi > 1e8 else Xi * T / math.pi
        B = Bfull if Xi > 1e8 else basis(nt, Fm, k, kmax)
        MB = B.conj().T @ E @ B
        KB = B.conj().T @ K @ B
        evTb = eigvalsh(MB); evKb = eigvalsh(KB)
        rows.append(dict(Xi=Xi, dim=B.shape[1], Tmax=float(evTb[-1]), Tmin=float(evTb[0]),
                         Kmax=float(evKb[-1]), Kmin=float(evKb[0]),
                         Pmax=ends(P, B)[0], Dmax=ends(D, B)[0],
                         structure_defect=float(np.abs(MB + KB).max()),
                         npos=int((evTb > 1e-8).sum()), nneg=int((evTb < -1e-8).sum())))
    res['bands'] = rows

    # frequency profile of the extreme eigenvectors of T
    w, V = np.linalg.eigh(E)
    xi = k * math.pi / T
    prof = {}
    for nm, idx in (('top', -1), ('bot', 0)):
        v = V[:, idx]
        Fv = np.abs(np.fft.fft(v.reshape(2, nt), axis=1)) ** 2 / nt
        tot = Fv.sum()
        prof[nm] = dict(lam=float(w[idx]), frac_below_loghalf=float(Fv[:, xi < loghalf].sum() / tot),
                        frac_below_logN=float(Fv[:, xi < logN].sum() / tot),
                        xi_mean=float((Fv * xi[None, :]).sum() / tot),
                        xi_rms=float(np.sqrt((Fv * xi[None, :] ** 2).sum() / tot)),
                        prof=[float(Fv[:, (xi >= a) & (xi < a + 1)].sum() / tot) for a in range(0, 30)],
                        line_share=float(Fv[0].sum() / tot))
    res['eigvec'] = prof
    if out:
        json.dump(res, open(out, 'w'), indent=1)
    return res


if __name__ == "__main__":
    print(f"N={N}  log N={logN:.4f}  log(N/2)={loghalf:.4f}")
    for a in [0.10, 0.06, 0.04]:
        t0 = time.time()
        res = run(a, out=os.path.join(HERE, f"expA_a{a:.2f}.json"))
        s = res['summary']
        print(f"\n=== alpha={a}  T={res['T']}  dt={res['dt']:.4f}  nt={res['nt']}  1/alpha={1/a:.1f} ===")
        print("  op    lambda_max   lambda_min     trace     #pos  #neg")
        for name in ['P', 'D', 'K', 'DK', 'T']:
            x = s[name]
            print(f"  {name:3s}  {x['lmax']:10.4f}  {x['lmin']:11.4f}  {x['tr']:9.3f}  {x.get('npos','-'):>5} {x.get('nneg','-'):>5}")
        print("  Xi       dim    T_max     T_min     K_max     K_min     P_max     D_max   |Q(E+K)Q|  npos nneg")
        for x in res['bands']:
            print(f"  {x['Xi']:7.3f} {x['dim']:5d} {x['Tmax']:9.4f} {x['Tmin']:9.4f} {x['Kmax']:9.4f} {x['Kmin']:9.4f} "
                  f"{x['Pmax']:9.3f} {x['Dmax']:9.3f}  {x['structure_defect']:.2e}  {x['npos']:4d} {x['nneg']:4d}")
        for nm in ('top', 'bot'):
            tv = res['eigvec'][nm]
            print(f"  {nm} eigvec of T: lambda={tv['lam']:.4f}  frac(xi<log(N/2))={tv['frac_below_loghalf']:.4f} "
                  f"frac(xi<log N)={tv['frac_below_logN']:.4f}  <xi>={tv['xi_mean']:.2f}  rms={tv['xi_rms']:.2f} "
                  f"alpha-line share={tv['line_share']:.3f}")
            print("     density by xi (0..29):", " ".join(f"{q:.3f}" for q in tv['prof']))
        print(f"  [{time.time() - t0:.0f}s]")
