"""Verify paired high restore arguments and count a shared case split."""
import hashlib
import re
import subprocess

ref = '315d20a4c3fd2e91085b340eaacfafb9e81ff30a'
digest = hashlib.sha256()
for q, sizes, expected in [(17,(60109,60269),90),(28,(233271,233662),132)]:
    tables = []
    before = after = 0
    for b,size in zip((7,9),sizes,strict=True):
        path = f'src/Uniform2754PairedLowProfile{q}B{b}Closed2752.lean'
        data = subprocess.check_output(['git','show',ref+':'+path])
        assert len(data)==size
        body = data.decode().split('match k,d,i with\n')[1].split('  | _,_,_ => (0,0)\n')[0]
        before += len(body.encode())
        table = {}
        for line in body.splitlines():
            key, args = re.fullmatch(r'  \| (\d+,\d+,(?:true|false)) => restore (.*)',line).groups()
            assert key not in table
            table[key] = args.split()
            assert len(table[key])==6
            for arg in table[key]:
                int(arg,0)
        assert len(table)==expected
        tables.append(table)
    left,right = tables
    assert list(left)==list(right)
    for key,(s,r,g,w,mask,z) in left.items():
        h = right[key][2]
        assert right[key]==[s,r,h,w,mask,z]
        assert g!=h
        shared = f'  | {key} => restore {s} {r} (if nine then {h} else {g}) {w} {mask} {z}\n'
        after += len(shared.encode())
        digest.update(shared.encode())
    print(q,expected,before,after,before-after)
print(digest.hexdigest())
