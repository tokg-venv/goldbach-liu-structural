
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
L,LT=band_L(Mg); print("shapes",L.shape,LT.shape)
x=np.ones(Mg.shape[1])
y=solve_banded((1,0),L,x); print("lower ok")
z=solve_banded((0,1),LT,y); print("upper ok",z[:3])
print("residual",np.max(np.abs(x-band_solve(Mg,x))))
