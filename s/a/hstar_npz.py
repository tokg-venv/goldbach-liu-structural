
"""s/a/hstar_npz.py -- h_* norm lower bound at N=194/262/382 (alpha=0.06, T=10, dt=0.03)
using stored paper-caliber operators.
  h_* = sum_{chi odd} a_chi,  a_chi = g_chi(s)/(1+s)  [paper convention g_chi].
Reads: rig/s3/op.npz (N=194, full M=dt*T and A) ; atk/c/cert2_N{262,382}.npz (Aa, F0=M Aa^T, G=dt Aa Aa^H).
Writes: s/a/hstar_npz.json
"""
import numpy as np, json, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, 's', 'a')
res = {}

# ---------------- N = 194 : full operator -------------------------------
Z = np.load(os.path.join(ROOT, 'rig', 's3', 'op.npz'))
MT, MP, MD, MK, A = Z['MT'], Z['MP'], Z['MD'], Z['MK'], Z['A']
dt = float(Z['dt']); ts = Z['ts']; M = len(ts); n = 2 * M
alpha, beta = float(Z['alpha']), 0.125
h = A.sum(axis=0)                       # h_* on the two-line grid (values at grid pts)
nh2 = float(np.vdot(h, h).real) * dt    # ||h_*||^2_{L2(Gamma_N)}
Th = MT @ h                             # values of (T_N h_*) at grid pts
nTh2 = float(np.vdot(Th, Th).real) * dt
Ph, Dh, Kh = MP @ h, MD @ h, MK @ h
R = float(np.vdot(h, Th).real) / float(np.vdot(h, h).real)   # dt cancels; <Th,h>/||h||^2
def Q(v):  # ||v||^2 (L2)
    return float(np.vdot(v, v).real) * dt
def cr(a, b):
    return float(np.vdot(a, b).real) * dt
res['N194'] = dict(
    n=n, dt=dt, alpha=alpha, beta=beta, T=float(Z['T']), nch=A.shape[0],
    norm_h2=nh2, sqrt_norm_h=math.sqrt(nh2),
    norm_Th2=nTh2, norm_Th=math.sqrt(nTh2), ratio=math.sqrt(nTh2 / nh2), R=R,
    # Cauchy-Schwarz check: ratio >= |R|
    cs_slack=math.sqrt(nTh2 / nh2) - abs(R),
    # quadratic-form decomposition <T h,h> = P - D - K
    qP=float(np.vdot(h, Ph).real) / float(np.vdot(h, h).real),
    qD=float(np.vdot(h, Dh).real) / float(np.vdot(h, h).real),
    qK=float(np.vdot(h, Kh).real) / float(np.vdot(h, h).real),
    # norm-square decomposition ||Th||^2
    nP2=Q(Ph), nD2=Q(Dh), nK2=Q(Kh),
    xPD=-2 * cr(Ph, Dh), xPK=-2 * cr(Ph, Kh), xDK=2 * cr(Dh, Kh),
    nT2_from_parts=Q(Ph) + Q(Dh) + Q(Kh) + (-2 * cr(Ph, Dh)) + (-2 * cr(Ph, Kh)) + 2 * cr(Dh, Kh),
    # T^2 route: <T^2 h,h> (must equal ||Th||^2 for Hermitian M)
    qT2=float(np.vdot(h, MT @ Th).real) / nh2,
    # eigen-info
    ev=np.linalg.eigvalsh(MT)[::-1][:4].tolist(),
    herm=float(np.abs(MT - MT.conj().T).max() / np.abs(MT).max()),
)
# top eigenvector overlap
w, U = np.linalg.eigh(MT)
v = U[:, -1]
res['N194']['top_eig'] = float(w[-1])
res['N194']['overlap_top'] = float(abs(np.vdot(v, h))**2 / (float(np.vdot(v, v).real) * float(np.vdot(h, h).real)))
# also L2/Hardy data: Fourier check of Hardy compatibility
h_al = h[:M]; h_be = h[M:]
xi = 2 * np.pi * np.fft.fftfreq(M, d=dt)
ha = np.fft.fft(h_al) / M        # hat h_alpha(xi) (discrete)
hb = np.fft.fft(h_be) / M
Delta = beta - alpha
rel = np.abs(hb - np.exp(Delta * xi) * ha) / np.maximum(np.abs(hb), 1e-300)
mask = np.abs(hb) > 1e-3 * np.abs(hb).max()
res['N194']['hardy_resid_max_supported'] = float(rel[mask].max())
res['N194']['hardy_resid_max'] = float(rel.max())
# H_N norm via psi: ||h||^2 = sum |hat h_alpha|^2 (1+e^{2 Delta xi}) dxi_freq, compare
dxi = 2 * np.pi / (M * dt)
psi_norm2 = float((np.abs(ha)**2 * (1 + np.exp(2 * Delta * xi))).sum() * dxi)
res['N194']['hn_norm2_fft'] = psi_norm2
res['N194']['hn_over_l2'] = psi_norm2 / nh2

# ---------------- N = 262, 382 : compressed data -------------------------
for N in (262, 382):
    C = np.load(os.path.join(ROOT, 'atk', 'c', f'cert2_N{N}.npz'), allow_pickle=False)
    meta = json.loads(str(C['meta']))
    Aa, F0, G = C['Aa'], C['F0'], C['G']      # Aa (nch,n), F0 = M Aa^T (n,nch), G = dt Aa Aa^H
    nch, nn = Aa.shape
    hh = Aa.T @ np.ones(nch, dtype=complex)    # h_*
    Mh = F0 @ np.ones(nch, dtype=complex)      # M h_*
    Gp = Aa @ Aa.conj().T                      # = G/dt
    one = np.ones(nch, dtype=complex)
    qTh = float(np.vdot(hh, Mh).real)           # <h, M h> = <M h, h>
    nrm2 = float(np.vdot(hh, hh).real)
    res[f'N{N}'] = dict(n=nn, nch=nch, dt=meta['dt'], alpha=meta['alpha'], T=meta['T'],
                        norm_h2=meta['dt'] * nrm2, norm_Th2=meta['dt'] * float(np.vdot(Mh, Mh).real),
                        ratio=float(np.linalg.norm(Mh) / np.linalg.norm(hh)),
                        R=qTh / nrm2, cs_slack=float(np.linalg.norm(Mh)/np.linalg.norm(hh)) - abs(qTh/nrm2),
                        normT_full=meta['normT_full'])

json.dump(res, open(os.path.join(OUT, 'hstar_npz.json'), 'w'), indent=1, default=float)
print(json.dumps(res, indent=1, default=float))