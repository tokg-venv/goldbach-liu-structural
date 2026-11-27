"""w3/fastchar.py -- batched implementation of the paper-convention operator ||T_N|| for general even N.

Math is IDENTICAL to u1/genchar.build_M (validated pipeline); only the g-matrix construction
is vectorised/batched (row-block batched FFT, vectorised Euler-Maclaurin tail, recurrences for
exp(-u*L) factors).  Validation: w3/validate_fast.py checks norm agreement to <1e-9 relative
against genchar.build_M on several N of each family.

Usage:
    import fastchar; r = fastchar.build_M_fast(N, T=10, dt=0.1)
"""
import os, sys, math, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for _d in [ROOT, os.path.join(ROOT, "u1"), os.path.join(ROOT, "sprint", "C")]:
    if _d not in sys.path:
        sys.path.insert(0, _d)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import genchar as GC
import scan2p as SC

NN, KK = SC.NN, SC.KK
BK = SC._BK

def _tail_batch(u):
    """Vectorised scan2p._tail: u complex array (b,) -> P, Pp arrays (b, M) later; returns ck, ckp (b,KK)."""
    b = u.shape[0]
    pf = u.copy()
    sd = 1.0 / u
    ck = np.empty((b, KK), dtype=np.complex128)
    ckp = np.empty((b, KK), dtype=np.complex128)
    for k in range(1, KK + 1):
        if k > 1:
            pf = pf * (u + 2 * k - 3) * (u + 2 * k - 2)
            sd = sd + 1.0 / (u + 2 * k - 3) + 1.0 / (u + 2 * k - 2)
        ck[:, k - 1] = BK[k - 1] * pf
        ckp[:, k - 1] = BK[k - 1] * pf * sd
    return ck, ckp

def lPN_all_fast(w, dt):
    """Vectorised scan2p._lPN_all: same sum, but uses k-recurrence in the imaginary part.

    w values must lie on the grid  w = sigma + i*k*dt  (sigma real, k integer).
    """
    p = LC._PR_XP_o.astype(np.float64); X = float(LC._XP); lX = math.log(X)
    out = np.empty(len(w), dtype=np.complex128)
    sig = np.asarray(w.real); im = np.asarray(w.imag)
    V = 40.0; npts = 1200
    v = np.linspace(0.0, V, npts)
    for s in np.unique(np.round(sig, 9)):
        idx = np.nonzero(np.abs(sig - s) < 5e-10)[0]
        ks = np.round(im[idx] / dt).astype(np.int64)
        Kp = max(int(ks.max()), 0)
        b = p ** (-s) / (p - 2.0)
        ratio = p ** (-1j * dt)
        tbase = (np.exp(-s * v) / (lX + v)).astype(np.complex128)
        tratio = np.exp(-1j * dt * v)
        Xbase = complex(X ** (-s)); Xratio = np.exp(-1j * dt * lX)
        tot = np.empty(Kp + 1, dtype=np.complex128)
        tail1 = np.empty(Kp + 1, dtype=np.complex128)
        cur = b.astype(np.complex128); curt = tbase.copy(); curx = Xbase
        for k in range(Kp + 1):
            tot[k] = np.log1p(cur).sum()
            tail1[k] = curx * np.trapezoid(curt, v)
            cur *= ratio; curt *= tratio; curx *= Xratio
        s2 = 2.0 * s
        tbase2 = (np.exp(-s2 * v) / (lX + v)).astype(np.complex128)
        tratio2 = np.exp(-2j * dt * v)
        Xbase2 = complex(X ** (-s2)); Xratio2 = np.exp(-2j * dt * lX)
        tail2 = np.empty(Kp + 1, dtype=np.complex128)
        curt2 = tbase2.copy(); curx2 = Xbase2
        for k in range(Kp + 1):
            tail2[k] = curx2 * np.trapezoid(curt2, v)
            curt2 *= tratio2; curx2 *= Xratio2
        for r, k in zip(idx, ks):
            kk = int(k)
            if kk >= 0:
                out[r] = tot[kk] + tail1[kk] - 0.5 * tail2[kk]
            else:
                out[r] = np.conj(tot[-kk] + tail1[-kk] - 0.5 * tail2[-kk])
    return out


def pieces_fast2(uw, N, dt):
    """Same output as scan2p.pieces_fast but with vectorised _lPN_all."""
    Zv = SC.zeta_val(uw)
    lPN = lPN_all_fast(uw, dt)
    D = SC._D_N_grid_fast(uw)
    for q in SC.odd_primes_of(N):
        if int(q) == 2:
            continue
        qf = float(q)
        r = qf ** (-(1.0 + uw))
        D -= math.log(qf) ** 2 * r / (1.0 - r)
        lPN -= np.log1p(qf ** (-uw) / (qf - 2.0))
    return D, np.exp(lPN), Zv


def g_matrix_fast(N, s_arr, charinfo=None, block=None, verbose=False):
    """Batched version of genchar.g_matrix (same output, same convention)."""
    t0 = time.time()
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    if charinfo is None:
        charinfo = GC.general_char_data(N)
    dims, shift_flat, odd_mask, phiN = charinfo[0], charinfo[1], charinfo[2], charinfo[3]
    dims = tuple(int(d) for d in dims)
    LOG, W, LW, Wk = SC.make_hz(shift_flat)
    ns = len(s_arr); nt = ns // 2
    ts = s_arr[:nt].imag.copy()
    nch = int(odd_mask.sum())
    M = int(shift_flat.size)
    dt = ts[1] - ts[0]
    lN = math.log(float(N))
    axes = tuple(range(1, len(dims) + 1))
    if block is None:
        # keep per-worker peak RSS well under 500 MB: cap block so ~8 (b,M) complex temps fit
        block = max(16, min(nt, int(8.0e6 / (16.0 * M))))
    LOGc = LOG.astype(np.complex128)
    g = np.empty((ns, nch), dtype=np.complex128)
    for si in range(2):
        sigma = s_arr[si * nt].real
        a_real = 0.5 + sigma
        u_all = a_real + 1j * ts
        Q = np.exp(-1j * dt * LOG)                       # (NN,M)
        base0 = (np.exp(-a_real * LOG) * np.exp(-1j * ts[0] * LOG)).astype(np.complex128)
        baseW0 = (np.exp(-a_real * LW) * np.exp(-1j * ts[0] * LW)).astype(np.complex128)
        qW = np.exp(-1j * dt * LW)                        # (M,)
        WkC = Wk.astype(np.complex128)                    # (KK,M)
        Wf = W.astype(np.complex128)
        CUR = base0.copy()
        EW = baseW0.copy()
        for j0 in range(0, nt, block):
            j1 = min(nt, j0 + block)
            b = j1 - j0
            # CUR, EW carried across blocks (advanced exactly b times inside the block)
            u = u_all[j0:j1]
            Z = np.empty((b, M), dtype=np.complex128)
            Zd = np.empty((b, M), dtype=np.complex128)
            EWb = np.empty((b, M), dtype=np.complex128)
            tmp2d = np.empty((NN, M), dtype=np.complex128)
            for jj in range(b):
                np.multiply(CUR, LOGc, out=tmp2d)
                Z[jj] = CUR.sum(axis=0)
                Zd[jj] = -tmp2d.sum(axis=0)
                EWb[jj] = EW
                CUR *= Q
                EW *= qW
            del tmp2d
            # --- tail (batched) ---
            ck, ckp = _tail_batch(u)
            um1 = u - 1.0
            P = Wf[None, :] / um1[:, None] + 0.5 + ck @ WkC
            Pp = -Wf[None, :] / (um1 * um1)[:, None] + ckp @ WkC
            Z += EWb * P
            Zd += EWb * (Pp - LW[None, :] * P)
            del P, Pp, EWb
            # --- batched inverse FFT over the character group ---
            F = np.fft.ifftn(Z.reshape((b,) + dims), axes=axes).reshape(b, M)
            Fd = np.fft.ifftn(Zd.reshape((b,) + dims), axes=axes).reshape(b, M)
            g[si * nt + j0: si * nt + j1, :] = (Fd / F)[:, odd_mask] - lN
            del Z, Zd, F, Fd
    if verbose:
        print("    g_matrix_fast: N=%d phi=%d nch=%d ns=%d block=%d %.2fs" % (
            N, phiN, nch, ns, block, time.time() - t0), flush=True)
    return g, phiN

def build_M_fast(N, alpha=None, beta=SC.BETA, T=SC.T, dt=SC.DT, charinfo=None,
                 block=None, verbose=False):
    """Same as genchar.build_M but with batched g_matrix."""
    if alpha is None:
        alpha = 1.0 / math.log(N)
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts]); n = len(s)
    SN = LC.S_ser(N)
    if charinfo is None:
        charinfo = GC.general_char_data(N)
    g, phiN = g_matrix_fast(N, s, charinfo=charinfo, block=block)
    P = (2.0 / phiN) * (g @ g.conj().T)
    del g
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = pieces_fast2(uw, N, dt)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    D = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    M = dt * E / den
    herm = float(np.abs(M - M.conj().T).max() / np.abs(M).max())
    M = 0.5 * (M + M.conj().T)
    ev = np.linalg.eigvalsh(M)
    norm = float(np.abs(ev).max())
    if verbose:
        print("  N=%d phi=%d nch=%d norm=%.9f herm=%.1e tot=%.2fs" % (
            N, phiN, g1.shape[0], norm, herm, time.time() - t0), flush=True)
    return dict(N=int(N), alpha=alpha, beta=beta, T=T, dt=dt, SN=SN, delta=SC.delta_N(N),
                norm=norm, nch=int(phiN / 2), phiN=phiN, herm=herm, secs=time.time() - t0)
