
import numpy as np, math, sys
sys.path.insert(0,'.')
from certify.riesz_f import FFun, bump_b, norm_formula
N=30030; alpha=1.0/math.log(N); beta=0.125; M=N/20.0
F=FFun(N,M,2*M)
nf2=norm_formula(F,N,alpha,beta)
print("norm_formula nf=",math.sqrt(nf2))
def bm(m): return bump_b(m,M,2*M)
def bdm(m):
    m=np.asarray(m,float); out=np.zeros_like(m); nz=(m>M)&(m<2*M)
    x=(m[nz]-M)/M
    out[nz]=bump_b(m[nz],M,2*M)*((1-2*x)/(x*x*(1-x)**2))/M
    return out
xq,wq=np.polynomial.legendre.leggauss(6000)
mm=0.5*M*xq+1.5*M; ww=0.5*M*wq
D=beta-alpha
integ=mm**(1+2*alpha)*(bm(mm)/2-mm*bdm(mm))**2/(1+mm**(-2*D))
val=np.sum(ww*integ)/(2*math.pi*N**2)
print("m-form with extra m, nf=",math.sqrt(val))
val2=np.sum(ww*mm**(2*alpha)*(bm(mm)/2-mm*bdm(mm))**2/(1+mm**(-2*D)))/(2*math.pi*N)
print("no-extra-m nf=",math.sqrt(val2))
print("peak (b/2-mb')^2 check", np.max((bm(mm)/2-mm*bdm(mm))**2))
