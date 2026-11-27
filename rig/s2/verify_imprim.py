"""rig/s2/verify_imprim.py -- INDEPENDENT verification that the paper's g_chi is the
imprimitive character-mod-N log derivative, and that g_imprim = g_prim + e_chi.

Check 1 (Re u > 1):  L_prim(u)=p^{-u} sum_a chi(a) zeta(u,a/p)
                    L_modN(u)=N^{-u} sum_{a odd} chi(a) zeta(u,a/N)
                    Euler products over primes q <= 1e5 for L_modN.
Check 2 (strip):    L_modN(u)=L_prim(u)*(1-chi(2)2^{-u})  [algebra, using Hurwitz]
                    => g_imprim = L_modN'/L_modN = g_prim + c log2 2^{-u}/(1-c 2^{-u})
Check 3: recompute P with the DIRECT imprimitive g (finite-difference of L_modN)
         and compare with P_paper computed via g_prim + e_chi.
"""
import numpy as np, math, json, sys, os, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
import ll_core as L

p=97; N=194; PHI=p-1

def L_prim(u, CHI):
    av = np.arange(1,p)/p
    return p**(-u)*(CHI @ L.hurwitz(u, av))

def L_modN(u, CHI):
    aa = np.arange(1,N,2)             # odd residues mod 194 (units except 97)
    a = aa/N
    res = aa % p                      # reduce mod p
    chimat = np.zeros((CHI.shape[0], len(aa)), dtype=np.complex128)
    ok = res != 0                     # chi(97)=chi(0)=0
    chimat[:, ok] = CHI[:, res[ok]-1]
    return N**(-u)*(chimat @ L.hurwitz(u, a))

def g_from_L(Lfun, u, h=1e-6, **kw):
    return (Lfun(u+h,**kw)-Lfun(u-h,**kw))/(2*h*Lfun(u,**kw))

if __name__=="__main__":
    CHI, js = L.char_table(p)
    c2 = CHI[:,1]
    out={}
    # check 1 at u=1.5: Euler product for L_modN over primes <= 1e5
    u = 1.5+0.7j
    PR = L.primes_upto(200000); PRo = PR[(PR!=2)&(PR!=p)]
    chiq = CHI[:, (PRo % p)-1]
    qpow = PRo.astype(float)**(-u)
    Lprod = np.exp(np.sum(np.log(1.0/(1.0-chiq*qpow[None,:])), axis=1))
    Ldir = L_modN(u, CHI)
    out['check1_max_rel_err_Eulerproduct_vs_Hurwitz'] = float(np.max(np.abs(Lprod-Ldir)/np.abs(Ldir)))
    # check 2 proportionality in the strip at u = 0.56+2j etc
    errs=[]
    for uu in [0.56+2.0j, 0.62-1.3j, 0.60+0.2j]:
        lhs = L_modN(uu, CHI); rhs = L_prim(uu, CHI)*(1.0 - c2*2.0**(-uu))
        errs.append(float(np.max(np.abs(lhs-rhs)/np.abs(lhs))))
    out['check2_max_rel_err_LmodN_vs_Lprim_times_2factor'] = max(errs)
    # check 3: g_imprim - g_prim vs e_chi in the strip (pointwise)
    errs=[]
    for uu in [0.56+2.0j, 0.62-1.3j, 0.60+0.2j, 0.56-4.1j]:
        gimp = (L_modN(uu+1e-6,CHI)-L_modN(uu-1e-6,CHI))/(2e-6*L_modN(uu,CHI))
        gp = np.array([L.g_chi(uu-0.5, p, CHI[i:i+1])[0] for i in range(len(js))])
        e = c2*math.log(2.0)*2.0**(-uu)/(1.0-c2*2.0**(-uu))
        errs.append(float(np.max(np.abs(gimp-gp-e))))
    out['check3_max_abs_err_gimprim_minus_gprim_minus_e'] = max(errs)
    print(json.dumps(out, indent=1))
