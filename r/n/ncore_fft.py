"""r/n/ncore_fft.py -- g_chi for N=2p (p odd prime) via the group FFT, so that huge p
(e.g. p ~ 11013, N > e^10) is affordable: no (nch x na) character matrix is formed.

For N=2p: residues a = odd, 1<=a<2p, p nmid a  <=> (Z/p)^* bijectively via a -> a mod p.
With primitive root g of p and k_a = ind_g(a mod p), chi_j(a) = omega^{j k_a}, omega=e^{2pi i/(p-1)}.
Hence  sum_a chi_j(a) Z[a,:] = sum_k omega^{j k} Z[a_k,:] = DFT over the cyclic group
(odd j only). Implemented with np.fft.
"""
import numpy as np, math, sys, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ll_core as LC
import ncore as NC

def prime_g_for_2p(p):
    assert bool(LC.primes_upto(p)[-1] == p), "p must be prime (N=2p)"
    g = LC.primitive_root(p)
    logt = np.zeros(p, dtype=np.int64); x = 1
    for k in range(p - 1):
        logt[x] = k; x = (x * g) % p
    return g, logt

def residues_perm(p, logt):
    """a = odd residues in (1,2p), p nmid a  ->  permutation perm[k] = position of residue with ind k."""
    a = np.arange(1, 2 * p); a = a[a % 2 == 1]; a = a[a % p != 0]
    k = logt[a % p]
    perm = np.empty(p - 1, dtype=np.int64)
    perm[k] = np.arange(len(a))
    return a, perm

def g_paper_2p_fft(p, s_arr, chunk=16):
    """(ns, nch) paper g_chi, N=2p, via g_prim (DFT) + e_chi(1/2+s)."""
    CHIjs = np.arange(p - 1)
    odd_j = CHIjs[CHIjs % 2 == 1]
    g, logt = prime_g_for_2p(p)
    a, perm = residues_perm(p, logt)
    u = 0.5 + np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    ns = len(u)
    out = np.empty((ns, len(odd_j)), np.complex128)
    lp = math.log(p); n = p - 1
    for i0 in range(0, ns, chunk):
        uc = u[i0:i0 + chunk]
        Z, Zd = NC.hurwitz_z_zd(uc, (a % p) / float(p), chunk=16)   # shifts must be reduced mod p
        Z = Z[perm, :]; Zd = Zd[perm, :]            # order by k = ind_g(a)
        # S_j = sum_k omega^{j k} X_k  with omega = e^{2pi i/n};  np.fft.fft uses e^{-2pi i jk/n}
        S = np.fft.ifft(Z, axis=0) * n
        Sd = np.fft.ifft(Zd, axis=0) * n
        S = S[odd_j, :]; Sd = Sd[odd_j, :]
        L = (p ** (-uc))[None, :] * S
        Lp = (p ** (-uc))[None, :] * (Sd - lp * S)
        out[i0:i0 + len(uc)] = (Lp / L).T
    # e_chi(1/2+s) = chi(2) log2/(2^u - chi(2));  chi_j(2) = omega^{j logt[2]}
    k2 = logt[2 % p]
    c2 = np.exp(2j * np.pi * odd_j * k2 / n)
    return out + c2[None, :] * NC.LOG2 / (2.0 ** u[:, None] - c2[None, :])
