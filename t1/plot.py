# -*- coding: utf-8 -*-
"""t1/plot.py — hand-rolled SVG plots (no matplotlib). Figures for task-68."""
import json, math, os

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423
TWO_C2 = 2.0*C2

def S_sing(N):
    m=int(N); s=TWO_C2
    if m%2==0:
        while m%2==0: m//=2
    p=3
    while p*p<=m:
        if m%p==0:
            s*=(p-1)/(p-2)
            while m%p==0: m//=p
        p+=2
    if m>1: s*=(m-1)/(m-2)
    return s

def eta_ll(N,S):
    L=math.log(N); h=math.log(L); return h*h*L**3/(N*S)

def Theta(eta): return 1.0/(2.0*math.sqrt(eta*(1.0-eta)))

def t_max(c):
    if c<=1.0: return 0.5
    return math.sqrt((1.0-math.sqrt(1.0-1.0/(c*c)))/2.0)

def esc(s):
    return (str(s).replace('&','&amp;').replace('<','&lt;').replace('>','&gt;'))

class Ax:
    def __init__(self, W, H, ml, mr, mt, mb):
        self.W,self.H,self.ml,self.mr,self.mt,self.mb = W,H,ml,mr,mt,mb
        self.items=[]
    def lim(self, xlo,xhi,ylo,yhi, lx=False, ly=False):
        self.xlo,self.xhi,self.ylo,self.yhi=xlo,xhi,ylo,yhi; self.lx,self.ly=lx,ly
    def px(self,x):
        if self.lx: x=math.log10(x); lo,hi=math.log10(self.xlo),math.log10(self.xhi)
        else: lo,hi=self.xlo,self.xhi
        return self.ml+(x-lo)/(hi-lo)*(self.W-self.ml-self.mr)
    def py(self,y):
        if self.ly: y=math.log10(y); lo,hi=math.log10(self.ylo),math.log10(self.yhi)
        else: lo,hi=self.ylo,self.yhi
        return self.H-self.mb-(y-lo)/(hi-lo)*(self.H-self.mt-self.mb)
    def add(self,s): self.items.append(s)
    def line(self,x1,y1,x2,y2,color='#333',w=1.2,dash=None):
        d=f' stroke-dasharray="{dash}"' if dash else ''
        self.add(f'<line x1="{self.px(x1):.1f}" y1="{self.py(y1):.1f}" x2="{self.px(x2):.1f}" y2="{self.py(y2):.1f}" stroke="{color}" stroke-width="{w}"{d}/>')
    def poly(self, pts, color='#1f4e79', w=1.6, dash=None):
        p=' '.join(f'{self.px(x):.1f},{self.py(y):.1f}' for x,y in pts)
        d=f' stroke-dasharray="{dash}"' if dash else ''
        self.add(f'<polyline points="{p}" fill="none" stroke="{color}" stroke-width="{w}"{d}/>')
    def dots(self, pts, color='#1f4e79', r=2.0, op=0.85):
        for x,y in pts:
            self.add(f'<circle cx="{self.px(x):.1f}" cy="{self.py(y):.1f}" r="{r}" fill="{color}" fill-opacity="{op}"/>')
    def text_px(self,x,y,s,size=11,anchor='start',color='#222'):
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{color}">{esc(s)}</text>')
    def text(self,x,y,s,size=11,anchor='start',color='#222'):
        self.text_px(self.px(x), self.py(y), s, size, anchor, color)
    def frame(self, xlabel='', ylabel='', title=''):
        self.add(f'<rect x="{self.ml}" y="{self.mt}" width="{self.W-self.ml-self.mr}" height="{self.H-self.mt-self.mb}" fill="none" stroke="#555" stroke-width="1"/>')
        self.add(f'<text x="{(self.ml+self.W-self.mr)/2}" y="{self.H-8}" font-size="12" text-anchor="middle" fill="#111">{esc(xlabel)}</text>')
        self.add(f'<text x="16" y="{(self.mt+self.H-self.mb)/2}" font-size="12" text-anchor="middle" transform="rotate(-90 16 {(self.mt+self.H-self.mb)/2})" fill="#111">{esc(ylabel)}</text>')
        if title: self.add(f'<text x="{self.ml}" y="{self.mt-16}" font-size="13" text-anchor="start" fill="#111">{esc(title)}</text>')
    def legend(self, items, xpx, ypx):
        for i,(lab,col,dash,shape) in enumerate(items):
            yy=ypx+i*16
            if shape=='line':
                d=f' stroke-dasharray="{dash}"' if dash else ''
                self.add(f'<line x1="{xpx}" y1="{yy}" x2="{xpx+24}" y2="{yy}" stroke="{col}" stroke-width="2"{d}/>')
            elif shape=='dot':
                self.add(f'<circle cx="{xpx+12}" cy="{yy}" r="3.2" fill="{col}"/>')
            self.add(f'<text x="{xpx+30}" y="{yy+3.5}" font-size="10.5" fill="#222">{esc(lab)}</text>')
    def svg(self):
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.W}" height="{self.H}" '
                f'viewBox="0 0 {self.W} {self.H}"><rect width="{self.W}" height="{self.H}" fill="#fff"/>'
                + ''.join(self.items) + '</svg>')

def main():
    root=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(root)
    R=json.load(open('t1/out/records.json')); recs=R['recs']; crit=R['crit']
    E10=math.exp(10.0)
    paper=[r for r in recs if r['N']>E10]
    out=[]

    # ---------- fig1: cbar and Theta vs N ----------
    A=Ax(1040,440,78,22,44,54); A.lim(2900,7.2e5,0.6,42,lx=True,ly=True)
    A.frame('N（对数轴）','c̄=‖T_N‖/δ_N 与 Θ(η_N(h))（对数轴）',
            '图1  h=loglog N，论文式 (2.28)： (S)(h) ⟺ c̄ ≤ Θ(η_N)。灰点=论文适用范围外 N<e¹⁰；蓝点=范围内 N>e¹⁰')
    # grid
    for v in [0.6,0.8,1.0,1.3,2,3,5,10,20,40]:
        A.line(2900,v,7.2e5,v,'#e8e8e8',0.7)
        A.text_px(A.ml-5, A.py(v)+3.5, f'{v:g}', 10, 'end')
    for v in [3000,1e4,3e4,1e5,3e5,7e5]:
        A.line(v,0.6,v,42,'#e8e8e8',0.7)
        A.text_px(A.px(v), A.H-A.mb+16, {3000:'3e3',10000:'1e4',30000:'3e4',100000:'1e5',300000:'3e5',700000:'7e5'}[v], 10, 'middle')
    A.line(2900,2/math.sqrt(3),7.2e5,2/math.sqrt(3),'#c0504d',1.4,'6,4')
    # smooth worst-family Theta curve (S=2C2) from admissibility region
    dense=[]
    N=3000
    while N<=7.2e5:
        eta=eta_ll(N,TWO_C2)
        if eta<=0.25: dense.append((N,Theta(eta)))
        N=int(N*1.005)+1
    A.poly(dense,'#e07b39',2.4)
    # actual Theta at sampled N
    th_pts=[]
    for r in recs:
        eta=eta_ll(r['N'],r['S'])
        if eta<=0.25: th_pts.append((r['N'],Theta(eta)))
    A.dots([(x,y) for x,y in th_pts if x<=E10],'#f2b183',1.8,0.9)
    A.dots([(x,y) for x,y in th_pts if x>E10],'#e07b39',2.2,0.95)
    A.dots([(r['N'],r['c']) for r in recs if r['N']<=E10],'#999999',2.2,0.8)
    A.dots([(r['N'],r['c']) for r in paper],'#1f4e79',2.8,0.9)
    A.line(E10,0.6,E10,42,'#555',1.2,'8,4')
    A.text_px(A.px(E10)+6, A.py(30), 'N=e¹⁰≈22026', 10, 'start','#555')
    # annotate 90014
    r9=[r for r in recs if r['N']==90014][0]
    eta9=eta_ll(90014,r9['S']); th9=Theta(eta9)
    A.line(90014,0.6,90014,42,'#2e7d32',1.0,'3,3')
    A.text_px(A.px(90014)-8, A.py(6.5), 'N=90014（最紧）c̄=1.840, Θ=1.910, ρ=0.964', 10, 'end','#2e7d32')
    A.legend([('c̄=‖T_N‖/δ_N（灰：N<e¹⁰；蓝：N>e¹⁰）','#1f4e79',None,'dot'),
              ('Θ(η_N)（橙点：实际 𝔖(N)）','#e07b39',None,'dot'),
              ('Θ_min(N)（𝔖=2C₂ 平滑）','#e07b39',None,'line'),
              ('Θ(1/4)=2/√3=1.1547','#c0504d','6,4','line')], 96, 92)
    open('t1/fig1_cbar_Theta_vs_N.svg','w').write(A.svg())

    # ---------- fig1b: rho ----------
    B=Ax(1040,400,78,22,44,54); B.lim(2900,7.2e5,0.0,2.0,lx=True)
    B.frame('N（对数轴）','ρ = c̄/Θ_ll(N)   （(S)(h) 在 N 处成立 ⟺ ρ≤1）',
            '图1b  h=loglog N：逐点 ρ_N；ρ>1 只出现在 N<e¹⁰（论文范围外），N>e¹⁰ 的 34 个抽样点全部 ρ<1（最坏 0.964 @N=90014）')
    for v in [0,0.25,0.5,0.75,1.0,1.25,1.5,1.75,2.0]:
        B.text_px(B.ml-5, B.py(v)+3.5, f'{v:.2f}', 10,'end')
        B.line(2900,v,7.2e5,v,'#eee',0.7)
    for v in [3000,1e4,3e4,1e5,3e5,7e5]:
        B.text_px(B.px(v), B.H-B.mb+16, {3000:'3e3',10000:'1e4',30000:'3e4',100000:'1e5',300000:'3e5',700000:'7e5'}[v], 10,'middle')
    B.line(2900,1.0,7.2e5,1.0,'#c0504d',1.6,'6,4')
    rho=[]
    for r in recs:
        eta=eta_ll(r['N'],r['S'])
        if eta<=0.25: rho.append((r['N'], r['c']*2*math.sqrt(eta*(1-eta))))
    B.dots([(x,y) for x,y in rho if x<=E10],'#999999',2.4,0.8)
    B.dots([(x,y) for x,y in rho if x>E10],'#1f4e79',2.8,0.95)
    B.line(E10,0,E10,2.0,'#555',1.2,'8,4')
    B.text_px(B.px(E10)+6, B.py(1.85), 'N=e¹⁰', 10,'start','#555')
    B.legend([('ρ_N（灰：N<e¹⁰；蓝：N>e¹⁰）','#1f4e79',None,'dot'),('ρ=1 门槛','#c0504d','6,4','line')], 600, 60)
    open('t1/fig1b_rho_vs_N.svg','w').write(B.svg())

    # ---------- fig2: critical curve h_crit ----------
    C=Ax(1040,460,78,22,44,54); C.lim(2900,7.2e5,0.8,30,lx=True,ly=True)
    C.frame('N（对数轴）','h（对数轴）',
            '图2  临界曲线：h_crit(N)=G·t_max(c̄_N)，G=𝔖/δ_N。 (S)(h) 在 N 处成立 ⟺ h(N) ≤ h_crit(N)')
    for v in [1,1.5,2,3,5,10,20,30]:
        C.line(2900,v,7.2e5,v,'#eee',0.7)
        C.text_px(C.ml-5, C.py(v)+3.5, f'{v:g}',10,'end')
    for v in [3000,1e4,3e4,1e5,3e5,7e5]:
        C.text_px(C.px(v), C.H-C.mb+16, {3000:'3e3',10000:'1e4',30000:'3e4',100000:'1e5',300000:'3e5',700000:'7e5'}[v], 10,'middle')
    C.poly([(x['N'],x['G']/2) for x in crit if x['N']>E10],'#7f7f7f',1.4,'4,4')
    xs=[3000*(1.006**k) for k in range(0,1100)]
    xs=[x for x in xs if x<=7.2e5]
    C.poly([(x,math.log(math.log(x))) for x in xs],'#2e7d32',2.2)
    C.poly([(x,0.88*math.log(x)**0.025) for x in xs],'#e07b39',2.0)
    C.dots([(x['N'],x['h_crit']) for x in crit if x['N']<=E10],'#999999',2.2,0.8)
    C.dots([(x['N'],x['h_crit']) for x in crit if x['N']>E10],'#1f4e79',2.6,0.95)
    C.line(E10,0.8,E10,30,'#555',1.2,'8,4')
    C.text_px(C.px(E10)+6, C.py(9.0), 'N=e¹⁰',10,'start','#555')
    C.text_px(C.px(1.05e5), C.py(1.15), '最紧：N=90014（h_crit=2.535, h_ll=2.434）',9,'start','#2e7d32')
    C.legend([('h_crit(N)（灰：N<e¹⁰；蓝：N>e¹⁰）','#1f4e79',None,'dot'),
              ('h=loglog N','#2e7d32',None,'line'),
              ('h=0.88(logN)^{1/40}','#e07b39',None,'line'),
              ('G/2（η=1/4 上限）','#7f7f7f','4,4','line')], 620, 74)
    open('t1/fig2_hcrit_vs_N.svg','w').write(C.svg())

    # ---------- fig3: normalized critical curve c_crit ----------
    D=Ax(1040,400,78,22,44,54); D.lim(2900,7.2e5,0.5,3.0,lx=True,ly=True)
    D.frame('N（对数轴）','c = h / loglog N（对数轴）',
            '图3  h=c·loglog N 的归一化临界曲线：c_crit(N)=h_crit(N)/loglog N；c≤c_crit(N) ⟺ (S) 在 N 处成立')
    for v in [0.5,0.75,1.0,1.5,2.0,3.0]:
        D.line(2900,v,7.2e5,v,'#eee',0.7)
        D.text_px(D.ml-5, D.py(v)+3.5, f'{v:g}',10,'end')
    for v in [3000,1e4,3e4,1e5,3e5,7e5]:
        D.text_px(D.px(v), D.H-D.mb+16, {3000:'3e3',10000:'1e4',30000:'3e4',100000:'1e5',300000:'3e5',700000:'7e5'}[v], 10,'middle')
    D.line(2900,1.0,7.2e5,1.0,'#1f4e79',1.6)
    cc=[(x['N'], x['h_crit']/x['h_ll']) for x in crit]
    cc_paper=[(x,y) for x,y in cc if x>E10]
    D.dots([(x,y) for x,y in cc if x<=E10],'#999999',2.2,0.8)
    D.dots(cc_paper,'#1f4e79',2.8,0.95)
    D.circ=[0,0]
    mn=min(cc_paper,key=lambda t:t[1])
    D.dots([mn],'#c00000',5.0,1.0)
    D.line(E10,0.5,E10,3.0,'#555',1.2,'8,4')
    D.text_px(D.px(E10)+6, D.py(2.6), 'N=e¹⁰',10,'start','#555')
    D.text_px(D.px(mn[0])-10, D.py(mn[1])-8, f'min c_crit={mn[1]:.4f} @N={mn[0]}',9,'end','#c00000')
    D.legend([('c_crit(N)=h_crit/loglog N（灰：N<e¹⁰；蓝：N>e¹⁰）','#1f4e79',None,'dot'),
              ('c=1（即 h=loglog N）','#1f4e79',None,'line'),
              ('论文范围内最小值','#c00000',None,'dot')], 500, 62)
    open('t1/fig3_ccrit_vs_N.svg','w').write(D.svg())

    # ---------- fig4: GRH gap ----------
    E=Ax(1040,400,88,22,44,54); E.lim(2e4,2e10,1,1e4,lx=True,ly=True)
    E.frame('N（对数轴）','(GRH 上界)/((S) 门槛) = 2h(logN)²√(1−η)/𝔖（对数轴）',
            '图4  GRH 已有上界 ‖T_N‖≲(logN)²（论文 (2.24)）与 (S)(h=loglog N) 门槛之比：→ ∞，故 GRH 不足以推出 (S)')
    for v in [1,3,10,30,100,300,1000,3000,10000]:
        E.line(2e4,v,2e10,v,'#eee',0.7)
        E.text_px(E.ml-5, E.py(v)+3.5, f'{v:g}',10,'end')
    for v in [2e4,1e5,1e6,1e7,1e8,1e9,1e10]:
        E.text_px(E.px(v), E.H-E.mb+16, {2e4:'2e4',1e5:'1e5',1e6:'1e6',1e7:'1e7',1e8:'1e8',1e9:'1e9',1e10:'1e10'}[v],10,'middle')
    def ratio(x,S=TWO_C2):
        L=math.log(x); h=math.log(L); eta=h*h*L**3/(x*S)
        return 2*h*L*L*math.sqrt(1-eta)/S if eta<=0.25 else None
    pts=[]
    x=2.2e4
    while x<=2e10:
        yy=ratio(x)
        if yy: pts.append((x,yy))
        x*=1.01
    E.poly(pts,'#1f4e79',2.2)
    E.line(2e4,1,2e10,1,'#c0504d',1.4,'6,4')
    for xx,anc in [(90014,'start'),(1e6,'start'),(1e10,'end')]:
        yy=ratio(xx)
        if yy:
            E.dots([(xx,yy)],'#2e7d32',4.2,1.0)
            dx = 6 if anc=='start' else -6
            E.text_px(E.px(xx)+dx,E.py(yy)-7,f'×{yy:.0f}',9,anc,'#2e7d32')
    E.legend([('2h(logN)²/𝔖，𝔖=2C₂ 最坏族 N=2p（C=1）','#1f4e79',None,'line'),('比值=1','#c0504d','6,4','line')], 400, 62)
    open('t1/fig4_GRH_gap.svg','w').write(E.svg())
    print('figs written',
          'n paper N=',len(paper),'n cbar/G=',len(crit))

if __name__=='__main__':
    main()
