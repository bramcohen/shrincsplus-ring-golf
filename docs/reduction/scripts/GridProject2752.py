"""Compare the actual physical grids, including holes and zero padding."""
import hashlib
import re
import subprocess

ref = '315d20a4c3fd2e91085b340eaacfafb9e81ff30a'


def table(name,n,size):
    path = 'src/Uniform2754RimArithmetic'+name+'.lean'
    raw = subprocess.check_output(['git','show',ref+':'+path])
    assert len(raw)==size
    text = raw.decode()
    data = {}
    for key,body in re.findall(r'(?m)^private def (g\w+) : List ℤ := \[(.*)\]$',text):
        assert key not in data
        row = [int(v.strip('()'),0) for v in body.split(',')]
        assert len(row)==n+1-int(key.split('_')[1])
        data[key] = row
    line = re.search(r'(?m)^def grid : Cap.Grid := \[(.*)\]$',text)[1]
    keys = line.split(',')
    assert len(keys)==10*(n+1)
    assert set(keys)==data.keys()|{'[]'}
    return [data.get(k,[]) for k in keys]


big = table('FusionEarly34DataClosed2752',34,1281639)
small = table('EndIntervalFresh28',28,690814)
scale = (1020*32400)**6
projection = []
for block in range(10):
    for c in range(29):
        row = big[block*35+c][:29-c]
        assert all(x%scale==0 for x in row)
        projection.append([x//scale for x in row])
assert projection==small
print(scale,len(small),small.count([]),sum(map(len,small)))
print(hashlib.sha256(''.join(','.join(map(str,row))+'\n' for row in small).encode()).hexdigest())
