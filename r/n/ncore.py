"""r/n/ncore.py -- general-N paper-convention operator T_N (task-32).

Paper facts (liu-goldbach.txt):
  (2.13)/(2.17): (T_N h)(s) = int_{Gamma_N} E_N(s,zbar)/((1+s)(1+zbar)) h(z) |dz|,
      Gamma_N = {alpha+it} u {beta+it}, |ds| arc length, NO 1/(2pi).
      P_N(s,zbar) = (2/phi(N)) sum_{chi in X_N^-} g_chi(s) conj(g_chi(z)),
      g_chi(s) = L'/L(1/2+s, chi),  X_N^- = ALL odd chi mod N, extended by 0 at non-units.
  (1.5): delta_N = sqrt(S(N)/N) (log N)^{3/2};   (1.2): S(N)=2C2 prod_{p|N,p>2}(p-1)/(p-2)
  (2.14): alpha_N = 1/log N, beta = 1/8
  (3.7): e_chi(u) = sum_{p|N, p nmid d_chi} chi*(p) log p/(p^u - chi*(p))
  (3.8): L(u,chi) = L(u,chi*) prod_{p|N, p nmid d}(1 - chi*(p) p^-u)

g_chi is computed DIRECTLY from the Hurwitz representation of the imprimitive L at modulus N
(genuine contour object, never a Dirichlet series):
   L(u,chi) = N^{-u} sum_{a in (Z/N)^*, 1<=a<N} chi(a) zeta(u, a/N),
   (L'/L)(u,chi) = [sum_a chi(a) zeta'(u,a/N) - log N sum_a chi(a) zeta(u,a/N)] / (same without log).
Cross-checked in verify.py against the Euler-factor route g_prim + sum e_chi^(p).
"""
import numpy as np, math, sys, os, hashlib
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
if ROOT not in sys.path: sys.path.insert(0, ROOT)
_A = os.path.join(ROOT, "audit", "a")
if _A not in sys.path: sys.path.insert(0, _A)
import ll_core as LC
from scipy.special import gamma as GAM
from scipy.special import zeta as _sczeta

LOG2 = math.log(2.0)
_BK = [float(LC._B[2 * k]) / math.factorial(2 * k) for k in range(1, 21)]   # K=20

# ============================================================ Hurwitz zeta + derivative (vectorised)
def hurwitz_z_zd(u, a, Nn=64, K=20, chunk=48):
    """zeta(u_i, a_j) and d/du zeta(u_i,a_j) -> (na,ns) each. a = array of fractional shifts."""
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    a = np.atleast_1d(np.asarray(a, dtype=np.complex128))
    na, ns = len(a), len(u)
    Z = np.empty((na, ns), np.complex128); Zd = np.empty((na, ns), np.complex128)
    karr = np.arange(1, K + 1); m2 = (2 * karr - 1).astype(float)
    Ck = np.array([_BK[k - 1] for k in karr])
    n = np.arange(Nn, dtype=float)
    base = a[:, None] + n[None, :]                 # (na,Nn)
    lb = np.log(base); w = a + Nn; lw = np.log(w)
    for i0 in range(0, ns, chunk):
        uc = u[i0:i0 + chunk]
        E = np.exp(-uc[None, None, :] * lb[:, :, None])       # (na,Nn,nc)
        T1 = E.sum(axis=1); T1d = -(E * lb[:, :, None]).sum(axis=1)
        um1 = uc - 1.0
        W = np.exp(-uc[None, :] * lw[:, None]); Ww = w[:, None] * W
        T2 = Ww / um1[None, :]
        T2d = Ww * (-lw[:, None] / um1[None, :] - 1.0 / um1[None, :] ** 2)
        Zc = T1 + T2 + 0.5 * W
        Zdc = T1d + T2d - 0.5 * lw[:, None] * W
        P = np.empty((len(uc), K), np.complex128); S = np.empty((len(uc), K), np.complex128)
        P[:, 0] = uc; S[:, 0] = 1.0 / uc
        for k in range(2, K + 1):
            P[:, k - 1] = P[:, k - 2] * (uc + (2 * k - 3)) * (uc + (2 * k - 2))
            S[:, k - 1] = S[:, k - 2] + 1.0 / (uc + (2 * k - 3)) + 1.0 / (uc + (2 * k - 2))
        for k in range(1, K + 1):
            Q = Ck[k - 1] * P[:, k - 1][None, :] * np.exp(-(uc + m2[k - 1])[None, :] * lw[:, None])
            Zc += Q; Zdc += Q * (S[:, k - 1][None, :] - lw[:, None])
        Z[:, i0:i0 + len(uc)] = Zc; Zd[:, i0:i0 + len(uc)] = Zdc
    return Z, Zd

# ============================================================ characters
def full_char_table(p):
    g = LC.primitive_root(p)
    logt = np.zeros(p, dtype=np.int64); x = 1
    for k in range(p - 1):
        logt[x] = k; x = (x * g) % p
    return np.exp(2j * np.pi * np.outer(np.arange(p - 1), logt[np.arange(1, p)]) / (p - 1))

def odd_primes_of(m):
    out = []; n = int(m)
    for q in LC.primes_upto(int(math.isqrt(n)) + 1):
        q = int(q)
        if n % q == 0:
            out.append(q)
            while n % q == 0: n //= q
    if n > 1: out.append(n)
    return out

def prime_factors_all(N):
    return odd_primes_of(N)   # includes 2 (odd_primes_of does not filter parity)

def totient(N):
    out = N
    for q in odd_primes_of(N): out = out // q * (q - 1)
    return out

def odd_char_table(N):
    """(a, CHI): a = residues 1<=a<N, gcd(a,N)=1; CHI (nch,na) = ALL odd characters mod N.
    Requires N = 2*m with m odd squarefree."""
    m = N // 2
    primes = odd_primes_of(m)
    tabs = [full_char_table(p) for p in primes]
    import itertools
    tuples = list(itertools.product(*[range(p - 1) for p in primes]))
    signs = [np.array([tabs[i][j, p - 2].real for j in range(p - 1)]) for i, p in enumerate(primes)]
    keep = [t for t in tuples if np.prod([signs[i][t[i]] for i in range(len(t))]) < 0]
    a = np.arange(1, N); a = a[a % 2 == 1]
    for p in primes: a = a[a % p != 0]
    CHI = np.ones((len(keep), len(a)), dtype=np.complex128)
    for i, p in enumerate(primes):
        sel = tabs[i][:, (a % p) - 1]
        CHI *= sel[np.array([t[i] for t in keep]), :]
    return a, CHI

_TAB = {}
def get_table(N):
    if N not in _TAB: _TAB[N] = odd_char_table(N)
    return _TAB[N]

# ============================================================ g_chi, paper convention
def g_paper_grid(N, s_arr, chunk=24):
    """(ns,nch) paper g_chi(s) = (L'/L)(1/2+s, chi mod N), all odd chi mod N, DIRECT mod-N Hurwitz."""
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    a, CHI = get_table(N)
    u = 0.5 + s_arr; ns = len(u)
    out = np.empty((ns, CHI.shape[0]), np.complex128)
    lN = math.log(float(N))
    for i0 in range(0, ns, chunk):
        uc = u[i0:i0 + chunk]
        Z, Zd = hurwitz_z_zd(uc, a / float(N))
        S = CHI @ Z; Sd = CHI @ Zd
        L = (N ** (-uc))[None, :] * S
        Lp = (N ** (-uc))[None, :] * (Sd - lN * S)
        out[i0:i0 + len(uc)] = (Lp / L).T
    return out

def g_euler_2p(p, s_arr, chunk=24):
    """Paper g_chi for N=2p by the Euler-factor route g_prim + e_chi(1/2+s) (p=2 the only term)."""
    CHI, js = LC.char_table(p)
    u = 0.5 + np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    ns = len(u); out = np.empty((ns, CHI.shape[0]), np.complex128)
    lc_ = math.log(p); av = np.arange(1, p) / float(p)
    for i0 in range(0, ns, chunk):
        uc = u[i0:i0 + chunk]
        Z, Zd = hurwitz_z_zd(uc, av)
        S = CHI @ Z; Sd = CHI @ Zd
        L = (p ** (-uc))[None, :] * S
        Lp = (p ** (-uc))[None, :] * (Sd - lc_ * S)
        out[i0:i0 + len(uc)] = (Lp / L).T
    c2 = CHI[:, 1][None, :]
    return out + c2 * LOG2 / (2.0 ** u[:, None] - c2)

# ============================================================ N-independent kernel pieces (cached)
_CACHE = {}
def _cache_key(uw):
    return hashlib.md5(uw.tobytes()).hexdigest()

def _pieces(w, N):
    """D_N(w), PN_N(w), zeta(w) for the w-grid, with per-N prime removal."""
    key = _cache_key(w)
    if key not in _CACHE:
        p = LC._PR_XP_o.astype(float); X = float(LC._XP)
        tot = np.zeros(len(w), dtype=np.complex128); step = 512
        for i0 in range(0, len(w), step):
            wc = w[i0:i0 + step]; acc = np.zeros(len(wc), dtype=np.complex128)
            for j0 in range(0, len(p), 1024):
                pp = p[j0:j0 + 1024]
                acc += np.log1p(pp[None, :] ** (-wc[:, None]) / (pp[None, :] - 2.0)).sum(axis=1)
            tot[i0:i0 + step] = acc
        def tail(wc, V=40.0, npts=2000):
            v = np.linspace(0.0, V, npts)[None, :]
            f = np.exp(-wc[:, None] * v) / (math.log(X) + v)
            return X ** (-wc) * np.trapezoid(f, v, axis=1)
        lPN_all = tot + tail(w) - 0.5 * tail(2 * w)
        Dfull = LC.D_N_grid(w, None)
        Zv = hurwitz_z_zd(w, np.array([1.0]))[0][0, :]
        _CACHE[key] = dict(lPN_all=lPN_all, Dfull=Dfull, Zv=Zv)
    c = _CACHE[key]
    D = c["Dfull"].copy(); lPN = c["lPN_all"].copy()
    for q in odd_primes_of(N):
        qf = float(q)
        r = qf ** (-(1.0 + w)); D -= math.log(qf) ** 2 * r / (1.0 - r)
        if q > 2: lPN -= np.log1p(qf ** (-w) / (qf - 2.0))
    return D, np.exp(lPN), c["Zv"]

# ============================================================ operator
def delta_N(N):
    return math.sqrt(LC.S_ser(N) / N) * math.log(N) ** 1.5

def build_M(N, alpha, beta=0.125, T=10.0, dt=0.1, gmode="direct", verbose=False,
            return_parts=False):
    import time
    t0 = time.time()
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts]); n = len(s)
    SN = LC.S_ser(N); phiN = float(totient(N))
    if gmode == "direct":
        g = g_paper_grid(N, s)
    elif gmode == "euler2p":
        g = g_euler_2p(N // 2, s)
    elif gmode == "fft2p":
        from ncore_fft import g_paper_2p_fft
        g = g_paper_2p_fft(N // 2, s)
    else:
        raise ValueError(gmode)
    t1 = time.time()
    P = (2.0 / phiN) * (g @ g.conj().T)
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 9) + 1j * np.round(W.imag, 9), return_inverse=True)
    idx = inv.reshape(W.shape)
    t2 = time.time()
    Dv, PNv, Zv = _pieces(uw, N)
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
    t3 = time.time()
    if verbose:
        print(f"  N={N} n={n} nch={g.shape[1]} phi={phiN:.0f} uniq_w={len(uw)} "
              f"g:{t1-t0:.0f}s P:{t2-t1:.0f}s DK:{t3-t2:.0f}s herm={herm:.1e}", flush=True)
    out = dict(M=M, s=s, delta=delta_N(N), SN=SN, N=N, alpha=alpha, beta=beta, T=T, dt=dt,
               n=n, herm=herm, ts=ts, nt=nt)
    if return_parts: out.update(P=P, D=D, K=K, g=g)
    return out

def spectra(d):
    ev = np.linalg.eigvalsh(d["M"])
    d["ev"] = ev
    return ev

def report(d, tag=""):
    ev = d.get("ev"); 
    if ev is None: ev = spectra(d)
    delta = d["delta"]; amax = float(np.abs(ev).max()); hs = float(np.sqrt((ev ** 2).sum()))
    exc = np.sort(np.abs(ev))[::-1]; exc = exc[exc > delta]
    print(f"{tag:10s} N={d['N']:6d} a={d['alpha']:.6f} b={d['beta']:.4f} T={d['T']:5.1f} dt={d['dt']:.4f} "
          f"n={d['n']:5d} S={d['SN']:.5f} delta={delta:.5f} ||T||={amax:.5f} R={amax/delta:.4f} "
          f"HS={hs:.3f} #exc={len(exc)} herm={d['herm']:.0e}", flush=True)
    return dict(N=d['N'], alpha=d['alpha'], beta=d['beta'], T=d['T'], dt=d['dt'], n=d['n'],
                S=d['SN'], delta=delta, norm=amax, R=amax/delta, HS=hs, nexc=int(len(exc)),
                herm=d['herm'])
