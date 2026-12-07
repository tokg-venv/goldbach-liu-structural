"""u1/genchar.py -- GENERAL even-N paper-convention operator ||T_N|| (extends sprint/C/scan2p.py).

scan2p.char_data asserts N=2*m with m odd.  Here we allow any even N = 2^a * m (m odd):
  (Z/N)^* = (Z/2^a)^* x (Z/m)^*,
  (Z/2^a)^* = trivial (a=1) | C2 (a=2) | C2 x C_{2^{a-2}} (a>=3, generators -1 and 5).
All odd characters mod N are obtained by one multidimensional ifft over the product group
(exactly the same trick as scan2p; the odd condition is sum of all character exponents odd,
because chi(-1) = prod_j (-1)^{l_j}).

Everything else (Hurwitz zeta, D_N/K_N/P_N(w), matrix assembly) is imported from scan2p
(the validated paper-convention pipeline).
"""
import sys, os, math, time
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "r", "n")]:
    if d not in sys.path:
        sys.path.insert(0, d)
import ll_core as LC
import scan2p as SC
from scipy.special import gamma as GAM

# ---------------------------------------------------------------- general character group
def _pow_table(g, d, q):
    pw = np.empty(d, dtype=np.int64)
    x = 1
    for t in range(d):
        pw[t] = x
        x = x * g % q
    return pw

def _two_part(a):
    """(dims2, residues mod 2^a) for (Z/2^a)^*, a>=1."""
    q = 2 ** a
    if a == 1:
        return [], np.ones((1,), dtype=np.int64)
    if a == 2:
        d0 = 2
        pw = _pow_table(3, d0, q)             # 3^0=1, 3^1=3
        return [d0], pw
    d0, d5 = 2, 2 ** (a - 2)
    p1 = _pow_table(-1 % q, d0, q)            # 1, q-1
    p5 = _pow_table(5, d5, q)                 # <5>
    R = (p1[:, None] * p5[None, :]) % q       # shape (d0,d5)
    return [d0, d5], R

def general_char_data(N):
    """Return (dims, shift_flat, odd_mask, phiN, meta).

    dims: tuple of cyclic factor sizes of (Z/N)^* (2-part first, then odd prime powers)
    shift_flat: a/N for all units a mod N (flattened in dims order)
    odd_mask: boolean over character index array (same flattening); selects chi(-1)=-1
    """
    assert N % 2 == 0
    a = 0
    mm = int(N)
    while mm % 2 == 0:
        mm //= 2; a += 1
    m = mm
    # odd part
    qe_list = SC.factor_powers(m) if m > 1 else []
    dims_m, gens_m = [], []
    for (q, e) in qe_list:
        qe = q ** e
        d = q ** (e - 1) * (q - 1)
        g = SC.primitive_root_power(q, e)
        Mi = m // qe
        inv = pow(Mi, -1, qe)
        G = (1 + (g - 1) * Mi * inv) % m       # CRT lift: G=g mod q^e, G=1 mod others
        dims_m.append(d); gens_m.append((G, d))
    U = np.ones((1,), dtype=np.int64)
    for (G, d) in gens_m:
        pw = _pow_table(G, d, m)
        U = (U[..., None] * pw[None, :]) % m
    U = U.reshape(tuple(dims_m)) if dims_m else np.ones((1,), dtype=np.int64)
    # 2-part
    dims2, R2 = _two_part(a)
    R2 = R2.reshape(tuple(dims2)) if dims2 else np.ones((1,), dtype=np.int64)
    # CRT combine: a = R2 + 2^a * t, t = (U - R2) * (2^a)^{-1} mod m
    m2 = 2 ** a
    if m > 1:
        inv = pow(m2 % m, -1, m)
        # broadcasting: 2-part axes then odd axes
        R2e = R2.reshape(R2.shape + (1,) * len(dims_m))
        Ue = U.reshape((1,) * len(dims2) + U.shape)
        t = ((Ue - R2e) * inv) % m
        A = (R2e + m2 * t) % N
    else:
        A = R2 % N
    dims = tuple(dims2) + tuple(dims_m)
    A = A.reshape(dims)
    shift_flat = np.ascontiguousarray(A.ravel().astype(np.float64) / float(N))
    # odd characters: chi(-1) = -1.
    #   a>=3: -1 = (-1)^1 * 5^0  => 2-part contributes (-1)^{l0} only (the 5-axis has NO parity);
    #   a==2: -1 = 3^1          => contributes (-1)^{l0};
    #   a==1: trivial 2-part;
    # odd part: -1 = g_i^{d_i/2} in every cyclic factor => contributes (-1)^{l_i}.
    nd2 = len(dims2)
    Ksum = np.zeros(dims, dtype=np.int64)
    for i, d in enumerate(dims):
        if nd2 >= 2 and i == 1:
            continue                      # 5-axis: -1 has exponent 0
        shp = [1] * len(dims); shp[i] = d
        Ksum = Ksum + np.arange(d, dtype=np.int64).reshape(shp)
    odd_mask = (Ksum % 2 == 1).ravel()
    phiN = int(np.prod(dims))
    return dims, shift_flat, odd_mask, phiN, dict(a=a, m=m, N=int(N))

# ---------------------------------------------------------------- g_matrix (general)
def g_matrix(N, s_arr, charinfo=None, verbose=False, direct=False):
    t0 = time.time()
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    if charinfo is None:
        charinfo = general_char_data(N)
    dims, shift_flat, odd_mask, phiN = charinfo[0], charinfo[1], charinfo[2], charinfo[3]
    LOG, W, LW, Wk = SC.make_hz(shift_flat)
    ns = len(s_arr); nt = ns // 2
    ts = s_arr[:nt].imag.copy()
    nch = int(odd_mask.sum())
    g = np.empty((ns, nch), dtype=np.complex128)
    lN = math.log(float(N))
    if direct:
        for i, s in enumerate(s_arr):
            u = 0.5 + s
            Z, Zd = SC.zeta_zd(u, LOG, W, LW, Wk)
            F = np.fft.ifftn(Z.reshape(dims)); Fd = np.fft.ifftn(Zd.reshape(dims))
            g[i, :] = (Fd.ravel() / F.ravel())[odd_mask] - lN
        if verbose:
            print("    g_matrix(direct) general: %.1fs" % (time.time() - t0), flush=True)
        return g, phiN
    # t-grid recurrence (same as scan2p)
    for si in range(2):
        sigma = s_arr[si * nt].real
        a_real = 0.5 + sigma
        dt = ts[1] - ts[0]
        Q = np.exp(-1j * dt * LOG)
        CUR = (np.exp(-a_real * LOG) * np.exp(-1j * ts[0] * LOG)).astype(np.complex128)
        for j in range(nt):
            u = a_real + 1j * ts[j]
            Z = np.zeros(W.shape[0], dtype=np.complex128)
            Zd = np.zeros(W.shape[0], dtype=np.complex128)
            for n0 in range(0, SC.NN, 16):
                C = CUR[n0:n0 + 16]; Lg = LOG[n0:n0 + 16]
                Z += C.sum(axis=0)
                Zd -= (C * Lg).sum(axis=0)
            EW = np.exp(-u * LW)
            P, Pp = SC._tail(u, W, LW, Wk)
            Z += EW * P
            Zd += EW * (Pp - LW * P)
            F = np.fft.ifftn(Z.reshape(dims)); Fd = np.fft.ifftn(Zd.reshape(dims))
            g[si * nt + j, :] = (Fd.ravel() / F.ravel())[odd_mask] - lN
            CUR *= Q
        del CUR, Q
    if verbose:
        print("    g_matrix general: N=%d phi=%d nch=%d ns=%d %.1fs" % (N, phiN, nch, ns, time.time() - t0), flush=True)
    return g, phiN

# ---------------------------------------------------------------- operator
def build_M(N, alpha=None, beta=SC.BETA, T=SC.T, dt=SC.DT, charinfo=None, verbose=False):
    if alpha is None:
        alpha = 1.0 / math.log(N)
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts]); n = len(s)
    SN = LC.S_ser(N)
    if charinfo is None:
        charinfo = general_char_data(N)
    g, phiN = g_matrix(N, s, charinfo=charinfo)
    P = (2.0 / phiN) * (g @ g.conj().T)
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = SC.pieces_fast(uw, N)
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
        print("  N=%d phi=%d nch=%d norm=%.7f herm=%.1e tot=%.1fs" % (N, phiN, g.shape[1], norm, herm, time.time()-t0), flush=True)
    return dict(N=int(N), alpha=alpha, beta=beta, T=T, dt=dt, SN=SN, delta=SC.delta_N(N),
                norm=norm, nch=g.shape[1], phiN=phiN, herm=herm, secs=time.time()-t0)
