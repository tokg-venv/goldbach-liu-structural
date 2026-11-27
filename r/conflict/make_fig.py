# -*- coding: utf-8 -*-
import json, math, os
from PIL import Image, ImageDraw, ImageFont
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "r", "conflict")
D = json.load(open(os.path.join(OUT, "data", "analysis.json")))
K = 2
W, H = 1780, 700
img = Image.new("RGB", (W*K, H*K), "white")
dr = ImageDraw.Draw(img)
FONT = "/System/Library/Fonts/Supplemental/Arial Unicode.ttf"
def F(size): return ImageFont.truetype(FONT, size*K)
def txt(x,y,s,size=12,color=(25,25,25)):
    dr.text((x,y),s,font=F(size),fill=color)
BLACK=(25,25,25); GREY=(135,135,135); GREEN=(20,118,48); ORANGE=(200,100,0); RED=(185,25,40); BLUE=(25,75,195); PURPLE=(105,45,145)

def ylabel(P, text, fs=14):
    f=F(fs); bb=dr.textbbox((0,0),text,font=f)
    tmp=Image.new("RGBA",(bb[2]+8*K,bb[3]+12*K),(255,255,255,0))
    ImageDraw.Draw(tmp).text((4*K,4*K),text,font=f,fill=BLACK)
    tmp=tmp.rotate(90,expand=True)
    img.paste(tmp,(int(P.l-52*K), int((P.t+P.b)/2-tmp.height/2)), tmp)

class P:
    def __init__(s,l,t,r,b,xmin,xmax,ymin,ymax):
        s.l,s.t,s.r,s.b=l*K,t*K,r*K,b*K; s.xmin,s.xmax,s.ymin,s.ymax=xmin,xmax,ymin,ymax
    def mx(s,x): return s.l+(x-s.xmin)/(s.xmax-s.xmin)*(s.r-s.l)
    def my(s,y): return s.b-(y-s.ymin)/(s.ymax-s.ymin)*(s.b-s.t)
    def box(s): dr.rectangle([s.l,s.t,s.r,s.b],outline=BLACK,width=2*K)
    def grid(s,xt,yt):
        for x in xt: dr.line([s.mx(x),s.t,s.mx(x),s.b],fill=(242,242,242),width=1*K)
        for y in yt: dr.line([s.l,s.my(y),s.r,s.my(y)],fill=(242,242,242),width=1*K)
    def xticks(s,ticks,fs=12):
        for x in ticks:
            X=s.mx(x); dr.line([X,s.b,X,s.b+5*K],fill=BLACK,width=1*K)
            lab="%g"%x; bb=dr.textbbox((0,0),lab,font=F(fs)); txt(X-(bb[2]-bb[0])/2,s.b+8*K,lab,fs)
    def yticks(s,ticks,fs=12):
        for y in ticks:
            Y=s.my(y); dr.line([s.l-5*K,Y,s.l,Y],fill=BLACK,width=1*K)
            lab="%g"%y; bb=dr.textbbox((0,0),lab,font=F(fs)); txt(s.l-12*K-(bb[2]-bb[0]),Y-(bb[3]-bb[1])/2-2*K,lab,fs)
    def plot(s,f,color,width=3,dash=False,n=700):
        pts=[]
        for i in range(n+1):
            x=s.xmin+(s.xmax-s.xmin)*i/n; y=f(x)
            if y<s.ymin-0.03 or y>s.ymax+0.03: continue
            pts.append((s.mx(x),s.my(y)))
        if not dash:
            if len(pts)>1: dr.line(pts,fill=color,width=width*K,joint="curve")
        else:
            for i in range(0,len(pts)-1,4): dr.line([pts[i],pts[min(i+2,len(pts)-1)]],fill=color,width=width*K)
    def dot(s,x,y,color,r=6,shape="o"):
        X,Y=s.mx(x),s.my(y); rr=r*K
        if shape=="o": dr.ellipse([X-rr,Y-rr,X+rr,Y+rr],fill=color,outline=BLACK,width=1*K)
        else: dr.rectangle([X-rr,Y-rr,X+rr,Y+rr],fill=color,outline=BLACK,width=1*K)

# -------- A --------
A=P(110,120,650,555,3,12,0.9,6.2)
A.box(); A.grid(list(range(3,13)),[1,2,3,4,5,6]); A.xticks(list(range(3,13))); A.yticks([1,2,3,4,5,6])
lin=lambda t:t*math.log(10); S0=1.320443
A.plot(lambda t: math.log10(math.sqrt(S0)*lin(t)**1.5),GREY,2,dash=True)
A.plot(lambda t: math.log10(1.2*math.sqrt(S0)*lin(t)**1.5),GREEN,4)
A.plot(lambda t: math.log10(lin(t)**2),ORANGE,3,dash=True)
A.plot(lambda t: math.log10(lin(t)**4),RED,3,dash=True)
for r in D["rows"]: A.dot(math.log10(r["N"]),math.log10(r["sqrtN_norm"]),GREEN,6)
A.dot(math.log10(30030),math.log10(D["rows"][-1]["sqrtN_norm"]),GREEN,7,"s")
txt(A.l, A.t-32*K, "A  幂律层面的“裸”对比（忽略阈值与量词）", 15)
ylabel(A,"log10( √N·‖T_N‖ )",14)
txt((A.l+A.r)/2-55*K, A.b+32*K, "log10 N", 14)
txt(A.mx(8.35), A.my(5.86), "证明实得 (logN)^{D+2}", 11, RED)
txt(A.mx(9.25), A.my(3.14), "声称 (logN)^D, D=2", 11, ORANGE)
txt(A.mx(8.45), A.my(2.31), "实测 1.2√S(logN)^{3/2}", 11, GREEN)
txt(A.mx(8.05), A.my(1.70), "(R) 边界 √S(logN)^{3/2}", 11, GREY)
Xc=A.mx(4.55)
for Y in range(int(A.t),int(A.b),14*K): dr.line([Xc,Y,Xc,min(Y+7*K,A.b)],fill=PURPLE,width=2*K)
txt(A.mx(3.12), A.my(5.86), "裸幂律交叉 N≈3–7 →", 11, PURPLE)
txt(A.mx(3.12), A.my(5.52), "（定理在此无内容，见 B）", 10, PURPLE)
txt(A.mx(4.85), A.my(1.10), "所有曲线在 N<X0 处只是形式外推；Hexagon 仅断言 N ≥ X0", 10, RED)

# -------- B --------
B=P(745,120,1215,555,0,1,0,1)
dr.rectangle([B.l,B.t,B.r,B.b],outline=BLACK,width=2*K)
u0,u1=-0.6,44.2
mu=lambda u:B.l+(u-u0)/(u1-u0)*(B.r-B.l)
ymid=(B.t+B.b)/2+20*K
dr.line([mu(u0),ymid,mu(u1),ymid],fill=BLACK,width=2*K)
for ut in range(0,45,5):
    X=mu(ut); dr.line([X,ymid-4*K,X,ymid+4*K],fill=BLACK,width=1*K)
    lab=str(ut); bb=dr.textbbox((0,0),lab,font=F(12)); txt(X-(bb[2]-bb[0])/2,ymid+8*K,lab,12)
txt(B.l, B.t-32*K, "B  真实尺度分离（三重对数坐标）", 15)
txt(B.l+2*K, B.t+1*K, "τ = log10 log10 log10 N", 11, GREY)
dr.line([mu(-0.28),ymid,mu(-0.18),ymid],fill=GREEN,width=10*K)
txt(mu(-0.05), ymid-60*K, "我们的 6 个 N：τ ∈ [-0.27, -0.19]", 12, GREEN)
txt(mu(-0.05), ymid-42*K, "(N = 2986 … 30030；定理在此完全无断言)", 10, GREEN)
dr.line([mu(1.22),ymid-3*K,mu(1.62),ymid+3*K],fill=ORANGE,width=8*K)
txt(mu(2.2), ymid+30*K, "若显式计入 c(u)：有效阈值 τ≈1.2–1.6", 10, ORANGE)
txt(mu(2.2), ymid+46*K, "(lnN≈10^16.9–10^41.7；τ 上仍比数据高 ≳1.4)", 10, ORANGE)
yg=B.t+110*K
dr.line([mu(-0.1),yg,mu(42.4),yg],fill=PURPLE,width=2*K)
dr.polygon([(mu(42.4),yg),(mu(42.4)-14*K,yg-7*K),(mu(42.4)-14*K,yg+7*K)],fill=PURPLE)
txt(mu(0.2), yg-44*K, "τ 坐标下 43 个数量级的空白", 12, PURPLE)
txt(mu(0.2), yg-25*K, "（log10log10N 坐标下约 10^43 倍差距）", 10, PURPLE)
xT=mu(42.89)
dr.line([xT,B.t+40*K,xT,B.b-16*K],fill=RED,width=5*K)
txt(xT-250*K, B.b-96*K, "Hexagon 有效域下界", 11, RED)
txt(xT-250*K, B.b-78*K, "X0 ≥ 10^(10^(10^42.9))", 11, RED)
txt(xT-250*K, B.b-60*K, "τ(X0)=42.89", 10, RED)
txt(B.l+2*K, B.b-24*K, "← 我们的数据区：定理无断言", 10, GREEN)
txt(mu(20.7), B.b-24*K, "定理“有内容”区间 →", 11, RED)

# -------- C --------
C=P(1275,120,1725,555,-0.35,2.35,0.45,1.42)
C.box(); C.grid([],[0.5,0.6,0.7,0.8,0.9,1.0,1.1,1.2,1.3,1.4]); C.yticks([0.5,0.6,0.7,0.8,0.9,1.0,1.1,1.2,1.3,1.4])
txt(C.l, C.t-32*K, "C  β 敏感性（T=10, dt=0.1）", 15)
ylabel(C,"‖T_N‖ / δ_N",13)
for i,b in enumerate(["1/8","1/6","1/4"]):
    X=C.mx(float(i)); dr.line([X,C.b,X,C.b+5*K],fill=BLACK,width=1*K)
    bb=dr.textbbox((0,0),b,font=F(13)); txt(X-(bb[2]-bb[0])/2,C.b+8*K,b,13)
txt((C.l+C.r)/2-60*K, C.b+32*K, "β   （α = 1/logN 固定）", 13)
yb=C.my(1.0)
for X in range(int(C.l),int(C.r),10*K): dr.line([X,yb,min(X+5*K,C.r),yb],fill=BLACK,width=1*K)
txt(C.mx(1.50), yb+5*K, "(R) 边界 1.0", 10, BLACK)
series=[("N=2986",[0.6210344102498262/0.47611675792807573,0.45996724995442684/0.47611675792807573,0.35831385530313115/0.47611675792807573],GREY),
        ("N=22054",[1.161720062406107,0.9309007103178872,0.7987148289845933],BLUE),
        ("N=30030",[0.8060852577636833,0.6471320523052685,0.552958381757592],RED)]
for name,ys,color in series:
    pts=[(C.mx(float(i)),C.my(y)) for i,y in enumerate(ys)]
    dr.line(pts,fill=color,width=3*K)
    for X,Y in pts:
        rr=5*K; dr.ellipse([X-rr,Y-rr,X+rr,Y+rr],fill=color,outline=BLACK,width=1*K)
    txt(pts[0][0]+12*K, pts[0][1]-15*K, name, 10, color)
for X,Y,color in [(C.mx(2.0),C.my(0.7987067465766201),BLUE),(C.mx(2.0),C.my(0.5529588278866746),RED)]:
    rr=9*K; dr.rectangle([X-rr,Y-rr,X+rr,Y+rr],outline=color,width=2*K)
txt(C.l+8*K, C.my(0.620), "□ pipeline B 交叉验证", 10)
txt(C.l+8*K, C.my(0.573), "β=1/8 即论文基线", 10)
txt(C.l+8*K, C.my(0.526), "加宽 β ⇒ ‖T_N‖ 降 20–45%", 10)
txt(C.l+8*K, C.my(0.479), "两管线一致 ⇒ 非数值不稳", 10)

img = img.resize((W,H), Image.LANCZOS)
img.save(os.path.join(OUT,"fig1_scale_separation.png"))
print("saved")