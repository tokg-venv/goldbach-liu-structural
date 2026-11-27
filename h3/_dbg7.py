
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from certify.riesz_f import FFun, bump_b, norm_formula
N=30030; al=1.0/math.log(N); be=0.125; M=N/20.0
bn,R=b_nodes(N); Mb,db=build_Mb(bn,N,al,be)
coef=bump_b(bn,M,2*M)[1:-1]
nf2=float(coef@band_solve(Mb,coef))
print("Mb nf=",math.sqrt(nf2),"  norm_formula nf=",math.sqrt(norm_formula(FFun(N,M,2*M),N,al,be)))
# inspect Mb entries near bump
i=int(np.searchsorted(bn,2252.0))-1
print("bn around",bn[i-2:i+3],"diag",Mb[0,i-2:i+3],"sub",Mb[1,i-2:i+3])
print("coef around",coef[i-2:i+3])
# compare integrand directly at a sample point
def integrand(m,c0,c1,h,t):
    v0=(1-t)/2+m/h; v1=t/2-m/h
    return kappa_fun(m,N,al,be)*(c0*v0+c1*v1)**2/(2*math.pi*N)
# element test: approximate total via dense quadrature of (b/2 - m b')^2 with numerical derivative
xg,wg=np.polynomial.legendre.leggauss(200)
mm=0.5*(2*M-M)*xg+1.5*M; wt=0.5*M*wg
bb=bump_b(mm,M,2*M)
bbp=np.gradient(bb,mm)
integ=kappa_fun(mm,N,al,be)*(bb/2-mm*bbp)**2
print("direct quadrature nf=",math.sqrt(np.sum(wt*integ)/(2*math.pi*N)))
