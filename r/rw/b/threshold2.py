import math
from mpmath import mp
mp.dps = 60
def cfit_log(u):
    return -mp.mpf('1.2054')*u*mp.log(u) - mp.mpf('4.044')
for D,eps in [(2,0.5),(2,0.2),(2,0.1),(1,0.9)]:
    u0 = 2+6*(D+2)/eps
    Lc = -cfit_log(u0)     # = log(1/c)
    ll = 6/eps*mp.e**Lc    # loglog X lower bound = (6/(eps c))
    print(f"D={D} eps={eps}: u0={u0:.1f}  log(1/c)={mp.nstr(Lc,6)}  1/c~10^{mp.nstr(Lc/mp.log(10),5)}  loglogX>=10^{mp.nstr(mp.log10(ll),5)}")
