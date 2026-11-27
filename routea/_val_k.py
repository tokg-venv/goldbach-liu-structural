import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import ll_core as L, fastzeta as FZ, toperator as O
N=194; SN=L.S_ser(N)
ss = np.array([0.06+1.3j, 0.09-2.2j, 0.125+0.7j])
zs = np.array([0.06-0.9j, 0.125+1.8j, 0.09-0.4j])   # this is zbar
# my kernel K_N(s, zbar) built by hand
p=97; SN=L.S_ser(N)
res_mine=[]; res_ll=[]
for s,zb in zip(ss,zs):
    w=s+zb
    G=lambda x: __import__('scipy.special',fromlist=['gamma']).gamma(x)
    Km_mine = G(0.5-s)*G(w)/G(0.5+zb) + G(0.5-zb)*G(w)/G(0.5+s) - G(0.5-s)*G(0.5-zb)/G(1-w)
    A = O.A_of_w(np.array([w]), SN, N)[0]
    res_mine.append(A*Km_mine)
    res_ll.append(L.K_N_beta(s, zb, SN, N))
print("K_N mine vs ll_core:", np.abs(np.array(res_mine)-np.array(res_ll)))
print("A(w) sample:", O.A_of_w(np.array([0.12+0.5j]), SN, N), L.S_ser(N)*np.exp(-(0.12+0.5j)*np.log(N))*L.zeta_c(0.12+0.5j)*L.P_N(0.12+0.5j,N))
