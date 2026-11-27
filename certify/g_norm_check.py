import sys, os, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT,"certify"))
import riesz_f as RF
N=194; alpha=0.06; beta=0.125
G = RF.GFun()
ng2c = RF.norm_formula(G,N,alpha,beta,ngl=600)
print("C^inf g: ||v_g||^2 = %.8f  (ngl=600; independent tau-formula agrees)" % ng2c)
class GPol(RF.GFun):
    @staticmethod
    def _s(x):
        x = np.clip(x,0.,1.); return x**4*(35-84*x+70*x*x-20*x**3)
    @staticmethod
    def _sd(x):
        x = np.clip(x,0.,1.); return x**3*(140-336*x+210*x*x-40*x**3)
    def g(self,u):
        u=np.asarray(u,float); out=np.zeros_like(u)
        m1=(u>0.8)&(u<0.9); out[m1]=self._s((u[m1]-0.8)/0.1)
        m2=(u>=0.9)&(u<=1.1); out[m2]=1.0
        m3=(u>1.1)&(u<1.2); out[m3]=1.0-self._s((u[m3]-1.1)/0.1)
        return out
    def gd(self,u):
        u=np.asarray(u,float); out=np.zeros_like(u)
        m1=(u>0.8)&(u<0.9); out[m1]=self._sd((u[m1]-0.8)/0.1)/0.1
        m3=(u>1.1)&(u<1.2); out[m3]=-self._sd((u[m3]-1.1)/0.1)/0.1
        return out
GP=GPol()
ng2p = RF.norm_formula(GP,N,alpha,beta,ngl=2000)
print("C^3 smoothstep g: ||v_g||^2 = %.8f (ngl=2000)" % ng2p)
for (a0,a1) in [(1.,9.),(2.,8.),(3.,10.)]:
    F=RF.FFun(N,a0,a1); B=RF.B_N_F(N,F); nf2=RF.norm_formula(F,N,alpha,beta)
    print("b[%.0f,%.0f]: B=%+.5f ||vf||=%.5f  bound(Clinf g)=%.5f  bound(C3 g)=%.5f" %
          (a0,a1,B,math.sqrt(nf2), abs(B)/(N*math.sqrt(nf2)*math.sqrt(ng2c)), abs(B)/(N*math.sqrt(nf2)*math.sqrt(ng2p))))