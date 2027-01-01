"""Audit the two syntax port ledgers against the selected source identities."""
from pathlib import Path
from hashlib import sha256
import sys
import json

root = Path(sys.argv[1])


def read(name, pin):
    data = (root/name).read_bytes()
    assert sha256(data).hexdigest() == pin
    return data.decode().splitlines()


scope = {n:(k,b,z) for n,k,b,z,_ in map(json.loads,read('all-commands',
    'fb48a117c2744aa0327fd5d74391f4ed143dcf8ab138b337b5a9532007b50eb9'))}
rv = {}
for row in read('rv-cost.tsv','ae584e9a069d540dbdc04c97f19df97cf1db8771d64b0793a6fcaad5ea1a2f48'):
    n,k,b,*r = row.split()
    assert scope[n][:2] == (k,b) and n not in rv
    rv[n] = tuple(map(int,r))
assert len(rv)==212 and sum(t[0] for t in rv.values())==922
for k in ('S','signer','written'):
    group = [v for n,v in rv.items() if scope[n][0]==k]
    print(k,len(group),*map(sum,zip(*group)))
retired = scope['Alias29RvTactic'][2]
net = sum(t[2] for t in rv.values())-retired
delta = overlap = calls = exact = 0
seen = set()
for row in read('merge17','d63083791057c54d5a30406dc1fc8ee7e3e3d5396c217496424b2591eed5cfec'):
    n,b,new,merged,*nums = row.split()
    assert n not in seen
    seen.add(n)
    if n not in scope:
        continue
    z,a,t,count = map(int,nums)
    assert scope[n][1:]==(b,z)
    exact += 1
    delta += a-z
    if n in rv:
        overlap += 1
        calls += count
        assert count==rv[n][0] and t-a==rv[n][2]
    else:
        assert not count and t==a and new==merged
assert (len(seen),exact,overlap,calls)==(493,481,11,88)
assert (net,delta)==(152176,172987)
print(exact,overlap,calls,net,delta,net+delta)
