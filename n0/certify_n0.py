"""n0/certify_n0.py -- 对任意 N 的显式 (f,g) 对做区间认证 (rig2 方法, 通用 N).
用法: ./.venv/bin/python n0/certify_n0.py n0/pair_N_bg.npz
输出: n0/certify_<N>_<bg>.json
"""
import sys, time, json, math, numpy as np, os
sys.path.insert(0,'.'); sys.path.insert(0,'rig2')
from lib_rig import *
from interval_bounds import outward_bounds

t00 = time.time()
pairfile = sys.argv[1]
z = np.load(pairfile)
N=int(z['N']); bg=float(z['bg']); Kmax=int(z['Kmax'])
nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
Qfloat = float(z['Q']) if 'Q' in z else None
Rmax=int(round(float(nodes[-1])))
print('== certify n0: %s =='%pairfile)
print('N=%d bg=%.4f Kmax=%d  nb=%d ng=%d  Rmax=%d'%(N,bg,Kmax,len(nodes),len(un),Rmax), flush=True)

out = dict(N=N, bg=bg, Kmax=Kmax, nb=len(nodes), ng=len(un), Rmax=Rmax, pairfile=pairfile, Q_float=Qfloat)

# ---------- (1) delta_N 严格区间 ----------
t0=time.time()
C2 = c2_interval(1000000)
delta_iv, S_iv = delta_N_interval(N, C2)
out.update(C2=outward_bounds(C2), S=outward_bounds(S_iv), delta=outward_bounds(delta_iv),
           delta_width=float(delta_iv.b-delta_iv.a))
print('\n[1] C_2 =', out['C2'], flush=True)
print('    S(N) =', out['S'], flush=True)
print('    delta_N =', out['delta'], '(%.1fs)' % (time.time()-t0), flush=True)

# ---------- (2) 范数 ----------
t0=time.time()
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
nf2, nf_werr, npieces, nit = norm_f_interval(nodes, c, N, al, dl, rel_tol=1e-7)
print('\n[2] ||v_f||^2 =', outward_bounds(nf2), '(pieces=%d, iters=%d, %.1fs)' %
      (npieces, nit, time.time()-t0), flush=True)
t0=time.time()
ng2, ng_rel = norm_g_interval(un, d, N, al, dl, rel_tol=1e-9)
nf_iv = IV.sqrt(nf2); ng_iv = IV.sqrt(ng2)
out.update(nf2=outward_bounds(nf2), ng2=outward_bounds(ng2),
           nf=outward_bounds(nf_iv), ng=outward_bounds(ng_iv),
           nf_pieces=int(npieces), nf_iters=int(nit), ng_relerr=float(ng_rel))
print('    ||v_g||^2 =', out['ng2'], '(%.1fs)' % (time.time()-t0), flush=True)
print('    ||v_f|| =', out['nf'], flush=True)
print('    ||v_g|| =', out['ng'], flush=True)

# ---------- (3) 算术 Lambda 和 ----------
t0=time.time()
Lam = sieve_spf(int(bg*N)+10)
ar_iv, nterms, mcount = arith_interval(nodes, c, un, d, N, Rmax, bg, Lam)
out.update(arith=outward_bounds(ar_iv), arith_nterms=int(nterms), arith_nm=int(mcount))
print('\n[3] 算术 Lambda 和 =', out['arith'], '(#terms=%d, #m=%d, %.1fs)' %
      (nterms, mcount, time.time()-t0), flush=True)

# ---------- (4) 模型项 ----------
t0=time.time()
ks, Jks, Eks, Rks = model_term_arrays(nodes, c, un, d, Kmax, N)
sumRJ = float(np.sum(Rks*Jks))
err_sumRJ = float(np.sum(Eks))
print('\n[4] sum_k R(k)J(k) = %.16e  (误差界 %.2e, maxR=%.4f, %.1fs)'%(sumRJ, err_sumRJ, Rks.max(), time.time()-t0), flush=True)
mod_iv = -(S_iv * (IV.mpf(sumRJ) + IV.mpf([-err_sumRJ, err_sumRJ])))
out.update(sumRJ=sumRJ, err_sumRJ=err_sumRJ, model=outward_bounds(mod_iv),
           sum_abs_RJ=float(np.sum(np.abs(Rks*Jks))), sum_abs_J=float(np.sum(np.abs(Jks))))
print('    Theta_K =', out['model'], flush=True)

# ---------- (5) RHS 与 Q ----------
rhs = ar_iv + mod_iv
out['rhs'] = outward_bounds(rhs)
print('\n[5] <T_N v_g,v_f> = RHS =', out['rhs'], flush=True)
if nf_iv.a <= 0 or ng_iv.a <= 0:
    raise ValueError('窗口范数的区间下界必须为正，才能认证这个商。')
quotient = abs(rhs) / (nf_iv * ng_iv)
Q_low, Q_high = outward_bounds(quotient + IV.mpf(['-1e-12', '1e-12']))
Q_low = max(0.0, Q_low)
out['Q'] = [Q_low, Q_high]
print('    Q = |RHS|/(||v_f|| ||v_g||) =', out['Q'], flush=True)

# ---------- (6) 判据 ----------
delta_hi = outward_bounds(delta_iv + IV.mpf('1e-12'))[1]
margin = Q_low - delta_hi
margin_rel = margin/delta_hi
err_abs = Q_high - Q_low
print('\n[6] Q_lo =', Q_low, 'vs delta_N_hi =', delta_hi, flush=True)
print('    余量 = %.6e  (相对 %.4f%%)   Q 区间宽 = %.2e ; 余量/区间宽 = %.1f'%(
    margin, 100*margin_rel, err_abs, (margin/err_abs if err_abs>0 else float('inf'))), flush=True)
verdict = 'CERTIFIED: Q > delta_N' if margin > 0 else 'NOT CERTIFIED'
print('    判决:', verdict, flush=True)
if Qfloat is not None:
    print('    [对照 float 管线] npz Q_float=%.12f  本区间中值=%.12f  diff=%.2e'%(
        Qfloat,(Q_low+Q_high)/2,(Q_low+Q_high)/2-Qfloat), flush=True)
out.update(margin=float(margin), margin_rel=float(margin_rel), Q_width=float(err_abs),
           coverage=(float(margin/err_abs) if err_abs>0 else None), verdict=verdict)
out['secs']=round(time.time()-t00,1)
fn = 'n0/certify_%d_bg%s.json'%(N, ('%g'%bg).replace('.','p'))
json.dump(out, open(fn,'w'), indent=1)
print('\n总耗时 %.1fs; 结果写入 %s'%(time.time()-t00, fn), flush=True)
