"""h8/compare.py -- 把 h8/bound_*.json 换成正确口径的 delta_N 并做 (S)/(R) 判据比较。

口径：delta_N = sqrt(S(N)/N)*(log N)^{3/2}，S(N)=2C2*prod_{p|N,p>2}(p-1)/(p-2)。
h5/lib.py 的 S_sing 在 N 含因子 2 且 N/2 为素数（或 2*p 型）时会漏掉最大奇素因子
（h6 已定位的 factor-2 bug）；N=30030 尤甚（漏 13，S 低 4.5%）。本文件用剥离因子 2
的正确实现，并断言 delta_N(30030)=0.4323102395875476（h6 逐位值）。
"""
import json, math

C2 = 0.6601618158468696
def S_sing_correct(N):
    s = 2.0*C2; x = int(N)
    while x % 2 == 0: x //= 2          # 先剥离因子 2（h6 的修正）
    p = 3
    while p*p <= x:
        if x % p == 0:
            s *= (p-1.0)/(p-2.0)
            while x % p == 0: x //= p
        p += 2
    if x > 2: s *= (x-1.0)/(x-2.0)
    return s

def delta_N(N):
    N = int(N)
    return math.sqrt(S_sing_correct(N)/N)*math.log(N)**1.5

def h_admissible(N):
    """h(N)=loglogN 若 admissible(eta<=1/4)，否则取 h_max=sqrt(N S/(4 (log N)^3))（eta=1/4）。"""
    S = S_sing_correct(N); L = math.log(N)
    hmax = math.sqrt(N*S/(4.0*L**3))
    h = math.log(L)
    return (h, 'loglog') if h <= hmax else (hmax, 'hmax')

def s_threshold_ratio(N):
    """(S) 门槛 / delta_N = 1/(2 sqrt(eta(1-eta)))，eta = h^2 (logN)^3/(N S)。"""
    S = S_sing_correct(N); L = math.log(N)
    h, tag = h_admissible(N)
    eta = h*h*L**3/(N*S)
    assert eta <= 0.25 + 1e-12, (N, eta)
    return 1.0/(2.0*math.sqrt(eta*(1.0-eta))), eta, h, tag

if __name__ == '__main__':
    # 口径断言
    assert abs(delta_N(30030) - 0.4323102395875476) < 5e-16, delta_N(30030)
    print("delta_N: 2986=%.9f 14002=%.9f 30030=%.9f" % (delta_N(2986), delta_N(14002), delta_N(30030)))
    print("S(N):    2986=%.6f 14002=%.6f 30030=%.6f" % (S_sing_correct(2986), S_sing_correct(14002), S_sing_correct(30030)))
    for N in (2986, 14002, 30030):
        r, eta, h, tag = s_threshold_ratio(N)
        print("N=%6d  (S)门槛/delta = %.4f  (eta=%.4f, h=%.3f[%s])" % (N, r, eta, h, tag))
    Tn = {2986:0.621032,14002:0.338172,30030:0.348450}
    print()
    hdr = "%-6s %-6s %8s %8s %8s | %8s %8s %8s %6s %6s" % (
        "N","b_g","Q","Q/d","Q/|T|","B","B/d","B/|T|","B/Q","B/thr")
    print(hdr)
    for N in (2986,14002,30030):
        data = json.load(open('h8/bound_%d.json'%N))
        r, eta, h, tag = s_threshold_ratio(N)
        for d in data:
            dl = delta_N(N)
            print("%-6d %-6.1f %8.5f %8.4f %8.3f | %8.4f %8.3f %8.2f %6.1f %6.1f" % (
                N, d['bg'], d['Q'], d['Q']/dl, d['Q']/Tn[N], d['B'], d['B']/dl, d['B']/Tn[N],
                d['B']/d['Q'], (d['B']/dl)/r))
    # 损失分解
    print()
    print("%-6s %-6s %10s %10s %10s %10s %10s %10s" % ("N","b_g","arith","model","B_arith","B_model","B_ar/ar","B_mo/mo"))
    for N in (2986,14002,30030):
        data = json.load(open('h8/bound_%d.json'%N))
        for d in data:
            print("%-6d %-6.1f %10.5f %10.5f %10.4f %10.4f %10.1f %10.0f" % (
                N, d['bg'], d['arith'], d['model'], d['B_arith'], d['B_model'],
                d['B_arith']/abs(d['arith']), d['B_model']/abs(d['model'])))
