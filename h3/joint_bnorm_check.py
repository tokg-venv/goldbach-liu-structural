
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from certify.riesz_f import FFun, bump_b, norm_formula
for N in [22054,30030,40026]:
    al=1.0/math.log(N); be=0.125
    bn=b_nodes(N)[0]
    for (a0,a1) in [(1.0,20.0),(2.0,10.0),(0.5,5.0),(10.0,100.0)]:
        Mb,_=build_Mb(bn,N,al,be)
        bfull=bump_b(bn,a0,a1); bint=bfull[1:-1]
        nf_fem=math.sqrt(float(bint@band_mv(Mb,bint)))
        nf_ref=math.sqrt(norm_formula(FFun(N,a0,a1),N,al,be))
        print("N=%6d b on [%5.1f,%5.1f]: FEM-norm=%.8f  Hexagon-formula=%.8f  reldiff=%.2e"%(N,a0,a1,nf_fem,nf_ref,abs(nf_fem-nf_ref)/nf_ref))
