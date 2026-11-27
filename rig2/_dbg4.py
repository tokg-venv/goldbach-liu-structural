
import sys, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); nodes=z['nodes_bn']; c=z['c']
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
print('al', al, 'dl', dl)
p = 2*al; q = 2*dl
print('p',p,'q',q)
C0u = float((p+q)**2 if False else 0)
# 直接测试 elem: 复制内部函数
ivn=[IV.mpf(float(x)) for x in nodes]; ivc=[IV.mpf(float(x)) for x in c]
def kappa(m): return m**p/(1+m**(-q))
a=ivn[0]; b=ivn[1]; La=ivc[0]; Lb=ivc[1]
h=b-a; s=(Lb-La)/h; alpha=La-s*a; beta=s; mid=(a+b)/2
I1 = alpha*alpha*h + alpha*beta*(b*b-a*a) + beta*beta*(b**3-a**3)/3
print('I1 =', I1, ' 实际 Int L^2 =', 5.621684e-05*(2*math.pi*N)/ (float((kappa(mid)).a)))
print('kappa(mid)=', kappa(mid))
print('km*I1 =', kappa(mid)*I1, ' norm contrib =', float((kappa(mid)*I1).a)/(2*math.pi*N))
print('direct elem=', 5.621684e-05)
# 检查 L 端点
print('L(a) should 15.83:', alpha+beta*a, ' L(b) should 19.79:', alpha+beta*b)
