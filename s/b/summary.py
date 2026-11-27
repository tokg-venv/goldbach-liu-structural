"""s/b/summary.py -- final summary: corrected ||T_N||, single-character residual norms,
(S)-threshold margins, and two-pipeline error estimate at N=2986."""
import json, glob, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.path.join(ROOT, 's', 'b', 'data')
import sys
sys.path.insert(0, ROOT)
import ll_core as LC

def thresh_S(N):
    """(S) is violated if ||T_N|| > S(N)/(2 h sqrt(1-eta)) for some admissible h.
    eta = h^2 (logN)^3/(N S) <= 1/4 => h_max = sqrt(N S/(4 (logN)^3));
    threshold(h_max) = delta_N/0.8660254 (delta_N = sqrt(S/N)(log N)^{3/2})."""
    S = LC.S_ser(N); L = math.log(N)
    delta = math.sqrt(S / N) * L ** 1.5
    eta = 0.25
    return delta / (2.0 * math.sqrt(eta * (1.0 - eta))), delta

rows = []
for f in sorted(glob.glob(os.path.join(DATA, 'N*_pA_*.json'))):
    d = json.load(open(f))
    if abs(d['alpha'] - 1.0 / math.log(d['N'])) > 1e-6:
        continue
    if d['T'] != 10.0:
        continue
    r = np.array(d['ratios']); q = np.array(d['quad'])
    thr, delta = thresh_S(d['N'])
    rows.append(dict(N=d['N'], alpha=d['alpha'], nch=d['nch'], n=d['n'], T=d['T'], dt=d['dt'],
                     normT=d['normT'], rmin=float(r.min()), rmax=float(r.max()),
                     rmean=float(r.mean()), qmax=float(q.max()),
                     delta=delta, thr=thr, ratio_thr=d['normT'] / thr, normT_over_delta=d['normT'] / delta,
                     herm=d['herm'], top=d['top'][:3]))
rows.sort(key=lambda z: z['N'])
print("=== Corrected paper-normalization operator (pipeline A: corrected P_N, correct D_N) ===")
print(f"{'N':>7} {'alpha':>9} {'nch':>5} {'||T||':>8} {'delta_N':>8} {'thr(S)':>8} {'||T||/thr':>9} "
      f"{'r_min':>6} {'r_max':>6} {'r_mean':>6}")
for z in rows:
    print(f"{z['N']:7d} {z['alpha']:9.6f} {z['nch']:5d} {z['normT']:8.4f} {z['delta']:8.4f} {z['thr']:8.4f} "
          f"{z['ratio_thr']:9.4f} {z['rmin']:6.4f} {z['rmax']:6.4f} {z['rmean']:6.4f}")

# ---- two-pipeline error estimate at N=2986 (A vs B, independent g and P_N/D routes)
ZA = np.load(os.path.join(DATA, 'N2986_aN_T10_dt0.1_pA_fft.npz'))
ZB = np.load(os.path.join(DATA, 'N2986_aN_T10_dt0.1_pB_direct.npz'))
E = ZA['M'] - ZB['M']
EF = float(np.linalg.norm(E))
n = E.shape[0]
E2 = float(np.linalg.norm(E, 2))
print()
print(f"[error] two independent pipelines at N=2986: ||E||_F={EF:.3e}  ||E||_2={E2:.3e}  n={n}")
print(f"[error] fp roundoff budget ~ 32*n*2.3e-16*||M|| = {32*n*2.3e-16*rows[0]['normT']:.2e}")
print(f"[error] certified (discrete) bound shrink per chi <= ||E||_F = {EF:.2e}; x3 safety = {3*EF:.2e}")
# per-chi certified lower bounds
FA, nA = ZA['F'], ZA['nrmA']
FB, nB = ZB['F'], ZB['nrmA']
rA = np.linalg.norm(FA, axis=0) / nA
rB = np.linalg.norm(FB, axis=0) / nB
cert = rA - EF - 3e-11
print(f"[cert] N=2986: r_A max={rA.max():.6f}; r_B max={rB.max():.6f}; |r_A-r_B|max={np.abs(rA-rB).max():.2e}")
print(f"[cert] per-chi certified lower bound min over chi = {cert.min():.6f}; max = {cert.max():.6f}")

# ---- alpha=0.06 cross-check table (from atk/c certs, for the record)
print()
print("=== alpha=0.06 (atk-c certificate regime) single-char residual norms (recomputed from cert npz) ===")
for N in (194, 262, 382):
    Z = np.load(os.path.join(ROOT, 'atk', 'c', f'cert2_N{N}.npz'), allow_pickle=False)
    G, F0 = Z['G'], Z['F0']; nch = G.shape[0]
    rr = np.array([float(np.linalg.norm(F0[:, j]) / math.sqrt(float(np.vdot(np.eye(nch)[j], G @ np.eye(nch)[j]).real)))
                   for j in range(nch)])
    print(f"N={N:4d} nch={nch:3d}  r_min={rr.min():.4f}  r_max={rr.max():.4f}  r_mean={rr.mean():.4f}  r_median={np.median(rr):.4f}")

out = dict(rows=rows,
           error_N2986=dict(EF=EF, E2=E2, n=n, roundoff=32*n*2.3e-16*rows[0]['normT'],
                            rA_max=float(rA.max()), rB_max=float(rB.max()),
                            cert_min=float(cert.min()), cert_max=float(cert.max())))
json.dump(out, open(os.path.join(ROOT, 's', 'b', 'summary.json'), 'w'), indent=1)
print("\nwrote s/b/summary.json")
