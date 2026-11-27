"""audit/a/g_imprim.py -- paper-convention (imprimitive) g_chi for N=194.

Paper definitions (liu-goldbach.txt):
  * line 232 / 728-731: X_N^- = ALL odd characters mod N, INCLUDING IMPRIMITIVE,
    extended by 0 at non-units.
  * line 415 and line 2282:  g_chi(s) = L'/L(1/2 + s, chi),  chi mod N.
  * eq. (3.8), lines 884-890: g_chi(s) = Z_chi(s) + L'/L(2,chi) - (1/2)G'/G(3/4+s/2)
    - G'/G(3/2) + e_chi(1/2+s) - e_chi(2), with (3.7):
       e_chi(u) = sum_{p|N, p nmid d_chi} chi*(p) log p / (p^u - chi*(p)).
    Euler product (lines 897-900): L(u,chi) = L(u,chi*) prod_{p|N,p nmid d}(1-chi*(p)p^-u).
  For N=194=2*97 every odd chi is induced from a primitive odd chi* mod 97 and the only
  extra prime is p=2, hence the exact identity used throughout this audit:
       g_imprim(s) = g_prim(s) + e_chi(1/2+s),   e_chi(u) = chi(2) log2/(2^u - chi(2)).
  (The -e_chi(2) in (3.8) is absorbed: (3.8) groups L'/L(2,chi) = L'/L(2,chi*)+e_chi(2).)

Two independent implementations are provided:
  (i)  logderiv_grid(u, residues, CHIvals, mod)  -- direct Hurwitz representation of
       L(u,chi)=mod^-u sum_{a coprime} chi(a) zeta(u,a/mod) for an ARBITRARY modulus
       (used with mod=194 and odd residues => genuinely imprimitive object);
  (ii) g_prim + e_chi  -- Euler-factor identity.
"""
import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import ll_core as lc


def hurwitz_d_arrays(u, a, Nn=64, K=20):
    """Zeta(u_j, a_i) and d/du Zeta(u_j,a_i) for arrays u (ns), a (na) -> (na,ns)."""
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    a = np.atleast_1d(np.asarray(a, dtype=float))
    na, ns = len(a), len(u)
    Z = np.empty((na, ns), np.complex128)
    Zd = np.empty((na, ns), np.complex128)
    B = lc._B
    karr = np.arange(1, K + 1)
    Ck = np.array([float(B[2 * k]) / math.factorial(2 * k) for k in karr])
    m2 = (2 * karr - 1).astype(float)
    n = np.arange(Nn, dtype=float)
    base = a[:, None] + n[None, :]            # (na,Nn)
    logbase = np.log(base)
    w = a + Nn                                # (na,)
    lw = np.log(w)
    step = 256
    for i0 in range(0, ns, step):
        uc = u[i0:i0 + step]                  # (nc,)
        E = np.exp(-uc[None, None, :] * logbase[:, :, None])   # (na,Nn,nc)
        T1 = E.sum(axis=1)
        T1d = -(E * logbase[:, :, None]).sum(axis=1)
        um1 = uc - 1.0
        W = np.exp(-uc[None, :] * lw[:, None])                 # (na,nc) = w^{-u}
        Ww = w[:, None] * W                       # w^{1-u}
        T2 = Ww / um1[None, :]
        T2d = Ww * (-lw[:, None] / um1[None, :] - 1.0 / um1[None, :] ** 2)
        T3 = 0.5 * W
        T3d = -0.5 * lw[:, None] * W
        Zc = T1 + T2 + T3
        Zdc = T1d + T2d + T3d
        # Bernoulli corrections: C_k (u)_{2k-1} w^{-u-2k+1}
        P = np.empty((len(uc), K), np.complex128)
        S = np.empty((len(uc), K), np.complex128)
        P[:, 0] = uc
        S[:, 0] = 1.0 / uc
        for k in range(2, K + 1):
            P[:, k - 1] = P[:, k - 2] * (uc + (2 * k - 3)) * (uc + (2 * k - 2))
            S[:, k - 1] = S[:, k - 2] + 1.0 / (uc + (2 * k - 3)) + 1.0 / (uc + (2 * k - 2))
        for k in range(1, K + 1):
            Wk = np.exp(-(uc + m2[k - 1])[None, :] * lw[:, None])   # (na,nc)
            Q = Ck[k - 1] * P[:, k - 1][None, :] * Wk
            Zc += Q
            Zdc += Q * (S[:, k - 1][None, :] - lw[:, None])
        Z[:, i0:i0 + len(uc)] = Zc
        Zd[:, i0:i0 + len(uc)] = Zdc
    return Z, Zd


def logderiv_grid(u, residues, CHIvals, mod, Nn=64, K=20):
    """L'/L(u, chi) for one character family. u (ns,), residues (na,), CHIvals (nch,na)."""
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    Z, Zd = hurwitz_d_arrays(u, residues, Nn=Nn, K=K)      # (na,ns)
    chi = np.asarray(CHIvals, dtype=np.complex128)          # (nch,na)
    S = chi @ Z                                             # (nch,ns)
    Sd = chi @ Zd
    pref = mod ** (-u)[None, :]
    L = pref * S
    Lp = pref * (Sd - math.log(mod) * S)
    return Lp / L


def residues_and_chi(p, mod, CHI_ref):
    """Residues a/mod (a coprime to mod) and the character values chi(a).

    CHI_ref: (nch, p-1) with CHI_ref[j, a-1] = chi_j(a) for a=1..p-1 (mod p table).
    For mod = p return the plain table; for mod = 2p (p odd) return odd residues with
    chi_2p(a) = chi_p(a mod p)."""
    if mod == p:
        res = np.arange(1, p) / float(p)
        return res, CHI_ref
    assert mod == 2 * p
    a = np.arange(1, mod)
    a = a[(a % 2 == 1) & (a % p != 0)]
    res = a / float(mod)
    vals = np.empty((CHI_ref.shape[0], len(a)), np.complex128)
    for j in range(CHI_ref.shape[0]):
        for k, av in enumerate(a):
            vals[j, k] = CHI_ref[j, (av % p) - 1]
    return res, vals


def g_prim_grid(s, p=97, CHI=None, Nn=64, K=20):
    """L'/L(1/2+s, chi*) for the primitive odd characters mod p (project convention)."""
    if CHI is None:
        CHI, _ = lc.char_table(p)
    res = np.arange(1, p) / float(p)
    u = 0.5 + np.asarray(s, dtype=np.complex128)
    return logderiv_grid(u, res, CHI, p, Nn=Nn, K=K)


def e_chi_grid(s, CHI, mod=194):
    """e_chi(1/2+s) = chi(2) log2 / (2^{1/2+s} - chi(2)) for N=2*97 (only p=2)."""
    chi2 = CHI[:, (2 % 97) - 1]      # = chi*(2)
    u = 0.5 + np.asarray(s, dtype=np.complex128)
    return (math.log(2.0) * chi2[:, None]) / (2.0 ** u[None, :] - chi2[:, None])


def g_imprim_grid(s, p=97, CHI=None):
    """Paper-convention g_chi(s) = L'/L(1/2+s, chi mod N) for the 48 odd chi mod 194."""
    if CHI is None:
        CHI, _ = lc.char_table(p)
    return g_prim_grid(s, p, CHI) + e_chi_grid(s, CHI)


def g_imprim_direct(s, p=97, CHI=None):
    """Independent path: Hurwitz representation with modulus N=2p directly (imprimitive)."""
    if CHI is None:
        CHI, _ = lc.char_table(p)
    res, vals = residues_and_chi(p, 2 * p, CHI)
    u = 0.5 + np.atleast_1d(np.asarray(s, dtype=np.complex128))
    return logderiv_grid(u, res, vals, 2 * p)
