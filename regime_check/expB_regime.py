"""
expB_regime.py -- ||T_N|| in the paper's own normalisation  alpha = 1/log N  with the *true* N = 2p,
                  compared with the regime the report used (N fixed, alpha tuned).

usage:
   python regime_check/expB_regime.py pilot            p=4001, alpha=1/log N, T-dependence + band table
   python regime_check/expB_regime.py S1               alpha = 1/log N, growing p
   python regime_check/expB_regime.py S2               fixed alpha, growing p  (crossover in r = alpha*log N)
"""
import sys, os, json, math, time, gc, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
sys.path.insert(0, HERE)
import ll_big as B
from scipy.linalg import eigvalsh


def measure(p, alpha, beta, T, dt=None, bands=None, full=False, verbose=True):
    N = 2 * p
    assert B.is_prime(p), f"{p} is not prime"
    t0 = time.time()
    r = B.build_big(N, alpha, beta, T, dt=dt, verbose=verbose)
    P, D, K, E, nt = r['P'], r['D'], r['K'], r['E'], r['nt']
    DK = D + K
    logN = math.log(N)
    out = dict(N=N, p=p, logN=logN, alpha=alpha, beta=beta, r=alpha * logN, T=T, dt=r['dt'],
               npts=r['npts'], Nt=r['Nt'])
    for name, M in dict(T=E, P=P, DK=DK).items():
        hi, lo = B.extremes(M)
        out[name] = dict(lmax=hi, lmin=lo, tr=float(np.trace(M).real), fro2=float((np.abs(M) ** 2).sum()))
    out['D'] = dict(lmax=B.extremes(D)[0])
    hi, v = B.extremes(E, vec=True)
    xi = np.abs(np.fft.fftfreq(nt) * nt) * math.pi / T
    Fv = np.abs(np.fft.fft(v.reshape(2, nt), axis=1)) ** 2
    tot = Fv.sum()
    out['topvec'] = dict(lam=hi, frac_below_loghalf=float(Fv[:, xi < math.log(N / 2)].sum() / tot),
                         xi_mean=float((Fv * xi[None, :]).sum() / tot),
                         xi_rms=float(np.sqrt((Fv * xi[None, :] ** 2).sum() / tot)),
                         line_share=float(Fv[0].sum() / tot),
                         prof=[float(Fv[:, (xi >= a) & (xi < a + 1)].sum() / tot) for a in range(0, 40)])
    if full:
        ev = eigvalsh(E)
        out['T'].update(npos=int((ev > 1e-9).sum()), nneg=int((ev < -1e-9).sum()))
        out['evT'] = [float(x) for x in ev[np.r_[np.arange(0, 12), np.arange(len(ev) - 40, len(ev))]]]
        del ev
    if bands:
        Fm = np.fft.fft(np.eye(nt), axis=0) / math.sqrt(nt)
        k = np.abs(np.fft.fftfreq(nt) * nt)
        rows = []
        for Xi in bands:
            kmax = nt / 2 if Xi > 1e8 else Xi * T / math.pi
            keep = np.where(k <= kmax + 1e-9)[0]
            Bm = np.zeros((2 * nt, 2 * len(keep)), dtype=np.complex128)
            Bm[:nt, :len(keep)] = Fm[:, keep]
            Bm[nt:, len(keep):] = Fm[:, keep]
            EB = Bm.conj().T @ E @ Bm
            KB = Bm.conj().T @ K @ Bm
            eE = eigvalsh(EB)
            eK = eigvalsh(KB)
            rows.append(dict(Xi=Xi, dim=Bm.shape[1], Tmax=float(eE[-1]), Tmin=float(eE[0]),
                             Kmax=float(eK[-1]), Kmin=float(eK[0]),
                             defect=float(np.abs(EB + KB).max()),
                             Pmax=float(eigvalsh(Bm.conj().T @ P @ Bm, subset_by_index=[Bm.shape[1] - 1, Bm.shape[1] - 1])[0]),
                             Dmax=float(eigvalsh(Bm.conj().T @ D @ Bm, subset_by_index=[Bm.shape[1] - 1, Bm.shape[1] - 1])[0])))
            del Bm, EB, KB
        out['bands'] = rows
    out['seconds'] = time.time() - t0
    del r, P, D, K, E, DK
    gc.collect()
    return out


def show(o):
    T, Pm, DK = o['T'], o['P'], o['DK']
    print(f"  N={o['N']} (p={o['p']})  logN={o['logN']:.3f}  alpha={o['alpha']:.4f} beta={o['beta']:.4f}  "
          f"r=alpha*logN={o['r']:.3f}  T={o['T']} dt={o['dt']:.4f} npts={o['npts']} Nt={o['Nt']}  [{o['seconds']:.0f}s]")
    print(f"    ||T||={T['lmax']:.6f}  min(T)={T['lmin']:.6f}   |P|={Pm['lmax']:.5f}  |D+K|={DK['lmax']:.5f} "
          f"min(D+K)={DK['lmin']:.5f}  |D|={o['D']['lmax']:.5f}")
    print(f"    alpha*||T||={o['alpha'] * T['lmax']:.5f}   ||T||/logN={T['lmax'] / o['logN']:.5f}   "
          f"trT={T['tr']:.4f} trP={Pm['tr']:.3f} trDK={DK['tr']:.3f}  ||T||_F={math.sqrt(T['fro2']):.4f}")
    tv = o['topvec']
    print(f"    top T-eigvec: frac(xi<log(N/2)={math.log(o['N'] / 2):.3f})={tv['frac_below_loghalf']:.4f}  "
          f"<xi>={tv['xi_mean']:.2f} rms={tv['xi_rms']:.2f} alpha-line share={tv['line_share']:.3f}")
    if 'npos' in T:
        print(f"    T spectrum: #pos={T['npos']} #neg={T['nneg']}  lowest={o['evT'][:6]}  highest={o['evT'][-8:]}")
    if 'bands' in o:
        print("    Xi      dim     T_max     T_min     K_max     K_min     P_max     D_max   |Q(T+K)Q|")
        for x in o['bands']:
            print(f"    {x['Xi']:6.2f} {x['dim']:6d} {x['Tmax']:9.5f} {x['Tmin']:9.5f} {x['Kmax']:9.5f} {x['Kmin']:9.5f} "
                  f"{x['Pmax']:9.4f} {x['Dmax']:9.4f}  {x['defect']:.2e}")
    sys.stdout.flush()


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "pilot"
    if mode == "pilot":
        res = []
        p = 4001
        alpha = 1 / math.log(2 * p)
        beta = (alpha + 0.125) / 2
        for T in [50.0, 100.0, 200.0]:
            o = measure(p, alpha, beta, T, bands=([2, 4, 6, 7, 7.6, 7.99, 8.5, 9, 10, 12, 16, 20, 30, 1e9] if T == 100.0 else None),
                        full=(T == 100.0))
            show(o)
            res.append(o)
        # dt check at T=100
        o = measure(p, alpha, beta, 100.0, dt=alpha / 4)
        print("  (dt halved)")
        show(o)
        res.append(o)
        json.dump(res, open(os.path.join(HERE, "expB_pilot.json"), "w"), indent=1)
    elif mode == "S1":
        res = []
        for p in [2003, 4001, 8009, 16007, 32003, 64007]:
            alpha = 1 / math.log(2 * p)
            beta = (alpha + 0.125) / 2
            o = measure(p, alpha, beta, 100.0, bands=([4, 7, 7.9, 8.3, 8.8, 9.5, 11, 14, 20, 1e9] if p == 2003 else None))
            show(o)
            res.append(o)
            json.dump(res, open(os.path.join(HERE, "expB_S1.json"), "w"), indent=1)
    elif mode == "S2":
        res = []
        p0 = 16007
        alpha = 1 / math.log(2 * p0)
        beta = (alpha + 0.125) / 2
        for p in [97, 191, 401, 809, 1601, 3203, 6421, 12821, 25667, 51347]:
            o = measure(p, alpha, beta, 100.0, bands=([2, 4, 6, 7, 8, 9, 10, 12, 16, 24, 1e9] if p == 25667 else None))
            show(o)
            res.append(o)
            json.dump(res, open(os.path.join(HERE, "expB_S2.json"), "w"), indent=1)
