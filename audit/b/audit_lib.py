"""
audit/b/audit_lib.py -- INDEPENDENT implementation of the paper-convention
(imprimitive, zero-extended) g_chi for N = 194 = 2*97.

Paper facts used (liu-goldbach.txt):
  * lines 728-731: X_N^- = all odd characters mod N, extended by zero off the units.
  * lines 796-799 / (2.13): g_chi(s) = (L'/L)(1/2+s, chi).
  * lines 884-890 / (3.8): g_chi contains the Euler-factor term e_chi(1/2+s).
  * lines 898-900: L(u,chi) = L(u,chi*) prod_{p|N, p nmid d_chi}(1 - chi*(p) p^{-u}).

For N = 2p with p = 97 prime every odd chi mod N has conductor d_chi = 97, so

    L(u, chi mod N) = L(u, chi_prim) * (1 - chi(2) 2^{-u}),
    g_chi^paper(s)  = g_chi^prim(s) + e_chi(1/2+s),
    e_chi(u)        = chi(2) log 2 / (2^u - chi(2)) = log2 * sum_{k>=1} chi(2)^k 2^{-ku}.

The primitive log-derivative g_prim is computed from the Hurwitz-zeta representation
of L(u,chi_prim) (NOT from a Dirichlet series in the strip); the paper one is
computed two independent ways:
   (A) g_prim + e_chi(1/2+s);
   (B) central finite difference of L_modN(u) = N^{-u} sum_{a odd, 97 nmid a} chi(a) zeta(u, a/N).
"""
import numpy as np, math, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import ll_core as LC          # numerical engine only (hurwitz, char_table, primes, S_ser); NOT its g_chi

LOG2 = math.log(2.0)
P = 97
N = 194

# ---------------------------------------------------------------- character table
def chars():
    """returns CHI (48 x 96) with CHI[i, a-1] = chi_i(a), a = 1..96, and the odd js."""
    return LC.char_table(P)

def chi2_vec(CHI):
    return CHI[:, 1].copy()          # a = 2 is at index 1 of arange(1,97)

# ---------------------------------------------------------------- L functions (Hurwitz representation)
def L_prim_vec(u, CHI):
    """L(u, chi_prim) for all 48 odd chars, u complex scalar.  chi_prim = chi mod 97."""
    av = np.arange(1, P) / P
    Z = LC.hurwitz(u, av)            # (96,)
    return P ** (-u) * (CHI @ Z)     # (48,)

def L_modN_vec(u, CHI):
    """L(u, chi mod N) with chi extended by zero off the units mod N=194."""
    aa = np.arange(1, N, 2)          # odd residues 1..193
    a = aa / N
    res = aa % P
    ok = res != 0                    # chi(97) = 0
    C = np.zeros((CHI.shape[0], len(aa)), dtype=np.complex128)
    C[:, ok] = CHI[:, res[ok] - 1]
    return N ** (-u) * (C @ LC.hurwitz(u, a))

def g_from_Lvec(Lfun, u, CHI, h=1e-5):
    """(L'/L)(u) for all chars by central difference."""
    return (Lfun(u + h, CHI) - Lfun(u - h, CHI)) / (2 * h * Lfun(u, CHI))

def g_prim_vec(s, CHI, h=1e-5):
    """g_chi^prim(s) = (L'/L)(1/2+s, chi_prim), Hurwitz finite difference."""
    return g_from_Lvec(L_prim_vec, 0.5 + np.asarray(s), CHI, h)

def e_chi_vec(u, CHI):
    """e_chi(u) = chi(2) log2 / (2^u - chi(2)) = log2 sum_k chi(2)^k 2^{-ku}."""
    c2 = chi2_vec(CHI)
    return c2 * LOG2 / (2.0 ** u - c2)

def g_imprim_vec(s, CHI, h=1e-5):
    """PAPER g_chi(s) = (L'/L)(1/2+s, chi mod N), route (A)."""
    return g_prim_vec(s, CHI, h) + e_chi_vec(0.5 + s, CHI)

def g_imprim_direct_vec(s, CHI, h=1e-5):
    """PAPER g_chi(s), route (B): finite difference of the zero-extended L."""
    return g_from_Lvec(L_modN_vec, 0.5 + np.asarray(s), CHI, h)

# ---------------------------------------------------------------- arithmetic character polynomials
def lam_upto(nmax):
    Lam = np.zeros(nmax + 1)
    for q in LC.primes_upto(nmax):
        pk, lq = q, math.log(q)
        while pk <= nmax:
            Lam[pk] = lq
            pk *= q
    return Lam

def phi_sin4(u):
    u = np.asarray(u, dtype=float)
    out = np.zeros_like(u)
    m = (u > 1.0/3) & (u < 2.0/3)
    out[m] = np.sin(3 * np.pi * u[m]) ** 4
    return out

def Pchi_vectors(chis, phi=phi_sin4, N=N, P=P):
    """Character polynomials P_chi = N^{-1/2} sum_n Lambda(n) chi(n) phi(n/N).

    Returns (paper, primitive) where
      paper     : sum over (n,N)=1  (zero-extended character; the paper's P(N));
      primitive : sum over (n,P)=1  (what the project's ll_core.g_chi would produce).
    """
    Lam = lam_upto(3 * N)
    ns = np.arange(1, 3 * N + 1)
    ph = phi(ns / N)
    lam = Lam[1:]
    keep = (ph > 0) & (lam > 0)
    ns, lam, ph = ns[keep], lam[keep], ph[keep]
    Pp = np.zeros(len(chis), dtype=np.complex128)
    Pr = np.zeros(len(chis), dtype=np.complex128)
    for n, l, w in zip(ns, lam, ph):
        r = n % P
        if r == 0:
            continue                      # chi_prim(n) = 0 too
        chi = chis[:, r - 1]
        Pr += l * chi * w
        if n % 2 == 1:                    # (n,N)=1 for N=2p
            Pp += l * chi * w
    return Pp / math.sqrt(N), Pr / math.sqrt(N)

def P_of(Pchi):
    return float(2.0 / (P - 1) * np.sum(np.abs(Pchi) ** 2))


# ---------------------------------------------------------------- vectorised Hurwitz grid (own implementation)
def hurwitz_grid(s, a, Nn=64, K=20):
    """Hurwitz zeta zeta(s_i, a_j) on the grid s_i (1-D), a_j (1-D).  Same asymptotic
    formula as LC.hurwitz but written with correct broadcasting (LC.hurwitz is scalar-in-s)."""
    s = np.asarray(s, dtype=np.complex128)[:, None]
    a = np.asarray(a, dtype=np.complex128)[None, :]
    ns, na = s.shape[0], a.shape[1]
    shape = (ns, na)
    tot = np.zeros(shape, dtype=np.complex128)
    for n in range(Nn):
        tot += (a + n) ** (-s)
    w = a + Nn
    tot += w ** (1.0 - s) / (s - 1.0) + 0.5 * w ** (-s)
    rs = None
    for k in range(1, K + 1):
        m = 2 * k - 1
        if k == 1:
            rs = np.broadcast_to(s, shape).copy()
        else:
            rs = rs * (s + (m - 2)) * (s + (m - 1))
        tot += float(LC._B[2 * k]) / math.factorial(2 * k) * rs * w ** (-s - 2 * k + 1)
    return tot

def L_prim_grid(u, CHI):
    """L(u, chi_prim) for u a 1-D complex array -> (len(u), 48)."""
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    av = np.arange(1, P) / P
    Z = hurwitz_grid(u, av)
    return P ** (-u[:, None]) * (Z @ CHI.T)

def L_modN_grid(u, CHI):
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    aa = np.arange(1, N, 2)
    a = aa / N
    res = aa % P
    ok = res != 0
    C = np.zeros((CHI.shape[0], len(aa)), dtype=np.complex128)
    C[:, ok] = CHI[:, res[ok] - 1]
    Z = hurwitz_grid(u, a)
    return N ** (-u[:, None]) * (Z @ C.T)

def g_prim_grid(s_arr, CHI, h=2e-5):
    """g_chi^prim(s_i) for a 1-D array s -> (ns, 48)."""
    u = 0.5 + np.asarray(s_arr, dtype=np.complex128)
    return (L_prim_grid(u + h, CHI) - L_prim_grid(u - h, CHI)) / (2 * h * L_prim_grid(u, CHI))

def g_imprim_grid(s_arr, CHI, h=2e-5):
    """Paper g_chi(s_i) -> (ns, 48)."""
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    return g_prim_grid(s_arr, CHI, h) + e_chi_grid(0.5 + s_arr, CHI)

def e_chi_grid(u, CHI):
    u = np.atleast_1d(np.asarray(u, dtype=np.complex128))
    c2 = chi2_vec(CHI)[None, :]
    return c2 * LOG2 / (2.0 ** u[:, None] - c2)

