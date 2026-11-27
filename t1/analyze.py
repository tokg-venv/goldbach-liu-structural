# -*- coding: utf-8 -*-
"""
t1/analyze.py — task-68: (S) 的强度分析
口径: 论文 Hypothesis S / Theorem 6.1 / Lemma 7.5 / Theorem 1.1（liu-goldbach.txt）
  eta_N = h^2 (log N)^3 / (N * S(N)),   h(N)>0, h->inf, eventually eta<=1/4
  (S)(h)  <=>  ||T_N|| <= S/(2 h sqrt(1-eta))  <=>  cbar <= Theta(eta):=1/(2 sqrt(eta(1-eta)))
  cbar := ||T_N||/delta_N,  delta_N = sqrt(S/N) (log N)^{3/2}
  G := S/delta_N = sqrt(N S)/(log N)^{3/2}  -> infinity
  Theta = G/(2 h sqrt(1-eta))  (tau := h/G, eta=tau^2, Theta = 1/(2 tau sqrt(1-tau^2)))
  临界函数: (S)(h) at N  <=>  h <= h_crit(N) := G * t_max(cbar),
              t_max(c)=sqrt((1-sqrt(1-1/c^2))/2) if c>1 else 1/2.
  存在 h->inf 使 (S) 成立  <=>  cbar = o(G)  <=>  ||T_N|| = o(S(N)).
"""
import json, math, os, csv
import numpy as np

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423  # Twin prime constant
TWO_C2 = 2.0*C2

def S_sing(N):
    """S(N) = 2 C2 prod_{p|N, p>2} (p-1)/(p-2), exact via trial division."""
    n = int(N); m = n; s = TWO_C2
    if m % 2 == 0:
        while m % 2 == 0: m //= 2
    p = 3
    while p*p <= m:
        if m % p == 0:
            s *= (p-1)/(p-2)
            while m % p == 0: m //= p
        p += 2
    if m > 1 and m > 2:
        s *= (m-1)/(m-2)
    return s

def delta(N, S):
    return math.sqrt(S/N)*math.log(N)**1.5

def Theta_from_eta(eta):
    return 1.0/(2.0*math.sqrt(eta*(1.0-eta)))

def eta_of_h(N, S, h):
    return h*h*math.log(N)**3/(N*S)

def t_max(c):
    if c <= 1.0:
        return 0.5
    return math.sqrt((1.0-math.sqrt(1.0-1.0/(c*c)))/2.0)

def h_crit(c):
    return c  # placeholder

def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    os.chdir(root)
    # ---------- load data ----------
    meas = {}   # N -> list of dict(c, dt, T, src)
    def add(N, c, dt, T, src):
        N = int(round(float(N)))
        meas.setdefault(N, []).append(dict(c=float(c), dt=float(dt), T=float(T), src=src))
    with open('h2/c/data/combined.csv') as f:
        for row in csv.DictReader(f):
            add(row['N'], row['c'], row['dt'], 10.0, 'h2/c/combined.csv')
    import glob
    for fn in sorted(glob.glob('h/a/data/scan_*.jsonl')):
        for line in open(fn):
            line=line.strip()
            if not line: continue
            d=json.loads(line)
            if 'c' in d and 'N' in d:
                add(d['N'], d['c'], d.get('dt',0.1), d.get('T',10.0), os.path.basename(fn))
    # select best measurement: min dt, then prefer T=10
    Ns=sorted(meas)
    recs=[]
    for N in Ns:
        cand=sorted(meas[N], key=lambda r:(round(r['dt'],4), 0 if r['T']==10 else 1, r['T']))
        r=cand[0]
        S=S_sing(N); d=delta(N,S); L=math.log(N)
        recs.append(dict(N=N,c=r['c'],S=S,delta=d,logN=L,dt=r['dt'],T=r['T'],src=r['src'],
                         n_meas=len(meas[N])))
    print('N points:', len(recs), 'N range:', recs[0]['N'], recs[-1]['N'])
    # ---------- acceptance ----------
    acc={}
    d30030=delta(30030,S_sing(30030))
    acc['delta_30030']=d30030
    acc['delta_30030_ok']=abs(d30030-0.4323102395875476)
    base={2986:0.62103,4006:0.55377,10006:0.37165,14002:0.33817,22054:0.28433,30030:0.34845}
    bl={}
    for N,val in base.items():
        r=[x for x in recs if x['N']==N]
        if r:
            Tn=r[0]['c']*r[0]['delta']
            bl[N]=dict(cbar=r[0]['c'],delta=r[0]['delta'],Tn=Tn,target=val,relerr=(Tn-val)/val)
    acc['six_point']=bl
    # ---------- h families ----------
    N_E10=math.exp(10.0)
    def family(hfun, name):
        rows=[]
        for r in recs:
            N=r['N']; S=r['S']; L=r['logN']; c=r['c']
            h=hfun(N,L)
            eta=eta_of_h(N,S,h)
            feas = eta<=0.25+1e-15
            if feas:
                Theta=Theta_from_eta(eta)
            else:
                Theta=None
            rows.append(dict(N=N,c=c,eta=eta,feas=feas,Theta=Theta,
                             rho=(c/Theta if feas else None)))
        good=[r for r in rows if r['N']>N_E10]
        allfeas=[r for r in rows if r['feas']]
        goodfeas=[r for r in good if r['feas']]
        fails=[r for r in goodfeas if r['rho']>1.0]
        worst=max(goodfeas,key=lambda r:r['rho']) if goodfeas else None
        worst_all=max(allfeas,key=lambda r:r['rho']) if allfeas else None
        out=dict(name=name,
                 n_total=len(rows), n_feas=len(allfeas),
                 n_paper=len(good), n_paper_feas=len(goodfeas),
                 n_fail_paper=len(fails),
                 frac_pass_paper=((len(goodfeas)-len(fails))/len(goodfeas) if goodfeas else None),
                 worst_paper=(dict(N=worst['N'],rho=worst['rho'],c=worst['c'],eta=worst['eta'],Theta=worst['Theta']) if worst else None),
                 worst_all=(dict(N=worst_all['N'],rho=worst_all['rho'],c=worst_all['c'],eta=worst_all['eta'],Theta=worst_all['Theta']) if worst_all else None),
                 n_fail_infeas_paper=len([r for r in good if not r['feas']]))
        return out, rows
    fams={}
    specs=[
        ('h=loglog N', lambda N,L: math.log(L)),
        ('h=0.5 loglog N', lambda N,L: 0.5*math.log(L)),
        ('h=0.8 loglog N', lambda N,L: 0.8*math.log(L)),
        ('h=1.2 loglog N', lambda N,L: 1.2*math.log(L)),
        ('h=2.0 loglog N', lambda N,L: 2.0*math.log(L)),
        ('h=0.88 (logN)^{1/40}', lambda N,L: 0.88*L**0.025),
        ('h=(logN)^{0.1}', lambda N,L: L**0.1),
        ('h=(logN)^{0.2}', lambda N,L: L**0.2),
        ('h=logloglog N', lambda N,L: math.log(math.log(L))),
    ]
    family_rows={}
    for name,hf in specs:
        out,rows=family(hf,name)
        fams[name]=out
        family_rows[name]=rows
        print(name, '| paper-range feasible n=%d/%d, fail=%d, worst rho=%.3f @N=%s'%(
            out['n_paper_feas'],out['n_paper'],out['n_fail_paper'],
            out['worst_paper']['rho'] if out['worst_paper'] else float('nan'),
            out['worst_paper']['N'] if out['worst_paper'] else '-'))
    # ---------- h_crit curve ----------
    crit=[]
    for r in recs:
        N=r['N']; S=r['S']; c=r['c']
        G=S/r['delta']
        hm=G*t_max(c)
        crit.append(dict(N=N,c=c,G=G,h_crit=hm,h_ll=math.log(r['logN']),
                         ratio_ll=math.log(r['logN'])/hm))
    worst_crit=max([x for x in crit if x['N']>N_E10], key=lambda x:x['ratio_ll'])
    print('h_crit: tightest (paper range) at N=%d: h_crit=%.4f, h_ll=%.4f, ratio=%.4f'%(
        worst_crit['N'],worst_crit['h_crit'],worst_crit['h_ll'],worst_crit['ratio_ll']))
    # ---------- asymptotic comparison GRH vs S ----------
    asym=[]
    for N in [22054,30030,90014,140002,700006,10**6,10**7,10**8,10**10]:
        S=S_sing(N) if N<=10**6 else 1.3203  # N=2p-like lower bound for large N (S>=2C2 always)
        if N>10**6: S=1.3203236
        d=delta(N,S); L=math.log(N); h=math.log(L); eta=eta_of_h(N,S,h)
        Theta=Theta_from_eta(eta) if eta<=0.25 else None
        cbar_grh=(L**2)/d          # C=1 in (2.24)
        asym.append(dict(N=N,S=S,delta=d,h=h,eta=eta,Theta=Theta,
                         cbar_grh=cbar_grh,
                         ratio_grh_over_Theta=(cbar_grh/Theta if Theta else None),
                         ratio_formula=2*h*(L**2)*math.sqrt(1-eta)/S if eta<=0.25 else None))
        print('asym N=%-10d eta=%.3e Theta=%s  cbar_GRH(=C(logN)^2/delta)=%.3e  ratio=%s'%(
            N,eta,('%.3f'%Theta if Theta else 'infeas'),cbar_grh,
            ('%.3e'%(cbar_grh/Theta) if Theta else 'infeas')))
    # ---------- minimal condition cbar = o(G) ----------
    mincond=[]
    for r in recs:
        G=r['S']/r['delta']
        mincond.append(dict(N=r['N'], c=r['c'], G=G, c_over_G=r['c']/G, cbar_times_loglog_over_G=r['c']*math.log(r['logN'])/G))
    mp=max([x for x in mincond if x['N']>N_E10],key=lambda x:x['c_over_G'])
    print('max cbar/G over paper range: %s at N=%d'%(mp['c_over_G'],mp['N']))
    # ---------- six baseline / notable table ----------
    notable=[2986,4006,10006,14002,22054,30030,90014,90026,140002,300002,700006,999958]
    tab=[]
    for N in notable:
        r=[x for x in recs if x['N']==N]
        if not r: continue
        r=r[0]; S=r['S']; L=r['logN']; h=math.log(L); eta=eta_of_h(N,S,h)
        feas=eta<=0.25; Theta=Theta_from_eta(eta) if feas else None
        G=S/r['delta']; hm=G*t_max(r['c'])
        tab.append(dict(N=N,c=r['c'],S=S,delta=r['delta'],h_ll=h,eta=eta,feas=feas,
                        Theta=Theta,rho=(r['c']/Theta if feas else None),G=G,h_crit=hm,
                        ratio_ll_h=h/hm,abs_norm_thresh=(S/(2*h*math.sqrt(1-eta)) if feas else None),
                        abs_norm=r['c']*r['delta']))
        print('N=%-7d cbar=%.4f S=%.5f delta=%.6f h=%.4f eta=%.4f feas=%s Theta=%s rho=%s h_crit=%.4f h/hcrit=%.4f'%(
            N,r['c'],S,r['delta'],h,eta,feas,('%.4f'%Theta if Theta else '-'),
            ('%.4f'%(r['c']/Theta) if Theta else '-'), hm, h/hm))
    out=dict(acceptance=acc, families=fams, crit_tightest=worst_crit,
             asymptotic=asym, minimal_max=mp, notable=tab,
             N_points=len(recs), N_E10=N_E10)
    os.makedirs('t1/out',exist_ok=True)
    json.dump(dict(summary=out), open('t1/out/analysis.json','w'), indent=1)
    # store full records for plotting
    json.dump(dict(recs=recs, crit=crit, family_rows=family_rows),
              open('t1/out/records.json','w'))
    print('\nwrote t1/out/analysis.json, t1/out/records.json')

if __name__=='__main__':
    main()
