import sys, math
sys.path.insert(0, '/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/h2/c')
import core
tests = [(2986,0.6210324),(4006,0.5537707),(10006,0.3716477),(14002,0.3381716),(22054,0.2843344),(30030,0.3484498)]
print('delta(30030)=%.16f expect 0.4323102395875476' % (math.sqrt(__import__('ll_core').S_ser(30030)/30030)*math.log(30030)**1.5))
for N,ref in tests:
    r = core.measure(N)
    print('N=%-6d norm=%.7f ref=%.7f rel=%.2e c=%.5f nP=%.3f nD=%.3f nK=%.3f nDK=%.3f t=%.1fs' % (N, r['norm'], ref, abs(r['norm']-ref)/ref, r['c'], r['nP'], r['nD'], r['nK'], r['nDK'], r['secs']))