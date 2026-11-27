"""Validate the norm implementation against rig/r2 (Hexagon difference identity, N=194, b in [3,10])."""
import numpy as np, math, sys
from scipy.integrate import quad
sys.path.insert(0, '.')
from certify.riesz_f import FFun, GFun, bump_b, bump_bd

N=194; alpha=0.06; beta=0.125; D=beta-alpha
F = FFun(N, 3.0, 10.0)      # b support [3,10] (m units), C^inf exp bump peak 1
G = GFun()                   # g = 1 on [9/10,11/10], transitions on [4/5,9/10],[11/10,6/5]
def norm2(F):
    f = lambda u: (N*u)**(2*alpha)*(F.f(u)/2 - u*F.fd(u))**2/(1+(N*u)**(-2*D))
    a,b = F.supp_u()
    val,_ = quad(f, a, b, limit=800, points=[a,b], epsabs=1e-16, epsrel=1e-12)
    return val/(2*math.pi)
nf2 = norm2(F); ng2 = norm2(G)
print("N=194, alpha=0.06")
print("||v_f||^2 =", nf2, " ||v_f|| =", math.sqrt(nf2))
print("||v_g||^2 =", ng2, " ||v_g|| =", math.sqrt(ng2))
print("||v_f||*||v_g|| =", math.sqrt(nf2*ng2), "  (rig/r2 implied: 0.3525)")
print("=> predicted bound  |B_N|/(N*prod) with |B_N|=3.4636667 :", 3.4636667/(N*math.sqrt(nf2*ng2)))
