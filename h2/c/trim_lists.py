import os
ROOT='/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
d=os.path.join(ROOT,'h2','c','data')
def rd(k):
    return [int(x) for x in open(os.path.join(d,k+'_list.txt')).read().split(',') if x.strip()]
S1=rd('S1'); S2=rd('S2'); S3=rd('S3'); S4=rd('S4')
S3b=[N for N in S3 if N<=25000]
S4b=[90014,90026,74986,114994]+[N for N in S4 if 40000<=N<=150000]
for k,v in [('S1',S1),('S2',S2),('S3',sorted(set(S3b))),('S4',sorted(set(S4b)))]:
    open(os.path.join(d,k+'_list.txt'),'w').write(','.join(map(str,v)))
    print(k,len(v))