"""Check two-slot overlap bounds from the WholeBundles and WholeShards schedules."""
from collections import deque
from hashlib import sha256
from pathlib import Path
import sys

packed_plans = {
 378: (160, 'c6fcc504deb01f6f743067eed27ee4809f138f7f89c5846ec06674404101afbf'),
 384: (160, '94fc70332a304c7b9f7fe636757cd276295b89aa911880eb5ca046f7db394c19')
}

fresh_plans = {
 364: (167, '35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f'),
 384: (164, '7c10f6e0275dd3da89a684a54aad43ba2e47b015556cb0ae207646f7ae479c18'),
 416: (160, '79a334e971aa4696ce07b4a67d2f8bb2ec601a11c1ccab7e0d58f45e98eb2846')
}

plans = {
 360: (167, '2ee62543f95207bcb1afd7a3072aaba83ce05fc2d78730e775d334b31ff0ec24'),
 378: (164, '70f24885e583dab1d5f64ac95dcdb0ccc95bb2db8e7a9596ab1db6e93a5517b9'),
 364: (164, 'e05fda426bebb057c20ae7540b523e371923439e32a1c2bdc8ef8c7dab9b75b0'),
 377: (162, 'd2a8682a4329d73b7a08e34eaed067e6f9f7f8dd750472870bbc029cb2bf851e'),
 393: (160, '33d42ca018c495dc502f615f90106da5ea90fe2d106f9c35f8a298de1bd47c1d'),
 376: (173, '8a0490be288eb05d1d8fa0052c4050c9a57ab2dc6b56d10116c2a88e98fd5310')
}


def bound(pair, weight):
    n = len(weight)
    s, t = 2*n, 2*n+1
    residual = [{} for _ in range(t+1)]
    def edge(i,j,c):
        residual[i][j] = c
        residual[j][i] = 0

    total = sum(weight)
    for i,w in enumerate(weight):
        edge(s,i,w)
        edge(n+i,t,w)
        for j in pair[i]:
            edge(i,n+j,total+1)
    flow = 0
    while True:
        level = {s:0}
        queue = deque([s])
        while queue:
            i = queue.popleft()
            for j,c in residual[i].items():
                if c and j not in level:
                    level[j] = level[i]+1
                    queue.append(j)
        if t not in level:
            break
        edges = [list(r) for r in residual]
        def send(i,w):
            if i==t:
                return w
            while edges[i]:
                j = edges[i][-1]
                c = residual[i][j]
                if c and level.get(j)==level[i]+1:
                    a = send(j,min(w,c))
                    if a:
                        residual[i][j] -= a
                        residual[j][i] += a
                        return a
                edges[i].pop()
            return 0
        while sent := send(s,total):
            flow += sent
    left = {i for i in range(n) if i in level}
    right = set().union(*(pair[i] for i in left))
    idle = sum(weight[i] for i in left)-sum(weight[j] for j in right)
    assert idle == total-flow
    A,B = left-right,right-left
    assert all(pair[i] <= B for i in A)
    assert sum(weight[i] for i in A)-sum(weight[i] for i in B)==idle
    return idle, sorted(A), sorted(B)


def report(n, stem, fresh=False, packed=False):
    units,digest = (packed_plans if packed else fresh_plans if fresh else plans)[n]
    data = Path(f'{stem}.{n}.tsv').read_bytes()
    assert sha256(data).hexdigest()==digest
    limit = units * 2**27
    prev, peak, work, start, stop = [], [], [], [], []
    for i,line in enumerate(data.decode().splitlines()):
        name,a,b,rss,_,deps,_ = line.split('\t')
        assert name == f'B{i:03}'
        a,b,rss = map(int,(a,b,rss))
        assert 0 <= a < b and 0 < rss <= limit
        start.append(a)
        stop.append(b)
        peak.append(rss)
        work.append(b-a)
        ps = {int(d[1:]) for d in deps.split()}
        assert all(j<i and stop[j]<=a for j in ps)
        prev.append(ps.union(*(prev[j] for j in ps)))
    assert len(work)==n
    pair = [{j for j in range(n) if j!=i and j not in prev[i] and i not in prev[j]
             and peak[i]+peak[j]<=limit} for i in range(n)]
    for i,a in enumerate(start):
        others = {j for j in range(n) if j!=i and start[j]<=a<stop[j]}
        assert len(others)<=1 and others<=pair[i]
    for kind,w in [('unit',[1]*n),('weighted',work)]:
        idle,A,B = bound(pair,w)
        total = sum(w)
        print(n,kind,total,idle,(total+idle+1)//2,max(stop) if kind=='weighted' else '-',
              'A',*A,'B',*B)

    if n != 376:
        scale = 100*sum(work)
        body = (6920422 - 364*940) if fresh else (6958009 - 517*940)
        times = [940*sum(work)+body*x for x in work]
        idle,A,B = bound(pair,times)
        total = sum(times)
        if packed or n in (360,378):
            for cap in ((159,159.9375,160) if packed else (160,164)):
                restricted = [{j for j in pair[i] if peak[i]+peak[j]<=cap*2**27}
                              for i in range(n)]
                extra,_,_ = bound(restricted,times)
                if cap == 159.9375:
                    assert total+extra >= 72000*scale
                print(n,'cap',cap/8,'idle',extra,'wall',(total+extra)/(2*scale))
            # Find the first pair threshold where the cut no longer rules out ten hours.
            caps = sorted({peak[i]+peak[j] for i in range(n) for j in pair[i]})
            lo,hi = -1,len(caps)-1
            assert total+idle < 72000*scale
            while hi-lo>1:
                mid = (lo+hi)//2
                restricted = [{j for j in pair[i] if peak[i]+peak[j]<=caps[mid]}
                              for i in range(n)]
                deficit,_,_ = bound(restricted,times)
                if total+deficit >= 72000*scale:
                    lo = mid
                else:
                    hi = mid
            print(n,'necessary bytes',caps[hi],caps[hi]/2**30)
        order = sorted(range(n),key=start.__getitem__)
        before = [[j for j in order if stop[j]<=start[i]] for i in range(n)]
        def ordered(durations):
            end = {}
            for i in order:
                end[i] = durations[i] + max((end[j] for j in before[i]),default=0)
            return max(end.values())
        upper = ordered(times)
        if fresh or n in (360,378):
            def price(cents):
                return [940*sum(work)+(cents-940*n)*x for x in work]
            def lower(durations):
                return sum(durations)+bound(pair,durations)[0]
            def last_pass(test,threshold):
                lo,hi = 940*n,7200000
                assert test(price(lo))<threshold<=test(price(hi))
                while hi-lo>1:
                    mid = (lo+hi)//2
                    if test(price(mid))<threshold:
                        lo = mid
                    else:
                        hi = mid
                return lo
            safe = last_pass(ordered,36000*scale)
            possible = last_pass(lower,72000*scale)
            print(n,'CPU cents',safe,possible,'checks',ordered(price(safe)),lower(price(possible+1)))
            if fresh:
                for cents in [6920422,8051160]:
                    w = price(cents + (n-364)*940)
                    print(n,sum(w)//sum(work),'interval', lower(w)//(2*scale),-(-ordered(w)//scale))
            if n==360:
                for cents in [6767608,7676817,7066341,7176652,7037433,7147744,6776611,6886922]:
                    w = price(cents)
                    print(n,cents,'interval',lower(w)//(2*scale),-(-ordered(w)//scale))
        assert total+idle<=2*upper
        print(n,'ordered',upper,upper/scale)
        print(n,'WTF6' if fresh else 'TR6',total, idle, scale, 'wall', (total+idle)/(2*scale),
              'idle',idle/scale,'A',len(A),'B',len(B))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    if sys.argv[1]=='--packed':
        for n in packed_plans:
            report(n,sys.argv[2],True,True)
        sys.exit(0)
    if sys.argv[1]=='--fresh':
        for n in fresh_plans:
            report(n,sys.argv[2],True)
        sys.exit(0)
    for n in plans:
        if n in (360,378):
            if len(sys.argv)>2:
                report(n,sys.argv[2])
        else:
            report(n,sys.argv[1])
