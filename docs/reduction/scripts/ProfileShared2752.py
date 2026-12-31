"""Verify paired high restore arguments and count a shared case split."""
import hashlib
import re
import subprocess

ref = '315d20a4c3fd2e91085b340eaacfafb9e81ff30a'
digest = hashlib.sha256()
compact = hashlib.sha256()
for q, sizes, expected in [(17,(60109,60269),90),(28,(233271,233662),132)]:
    gain = fields = selected = changed = 0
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
        width = int(w)
        old = int(z,0)
        count = int(mask,0).bit_count()
        assert int(mask,0) < 1 << int(r)
        fields += count
        packed = 0
        for index in reversed(range(count)):
            limb = old >> (width*index) & ((1 << width)-1)
            assert limb > 0
            offset = (limb & -limb).bit_length()-1
            mantissa = limb >> offset
            length = mantissa.bit_length()
            assert max(offset,length)<256
            packed = (((packed << length) | mantissa) << 16) | (length << 8) | offset
        decoded = 0
        rest = packed
        for index in range(count):
            offset = rest & 255
            length = (rest >> 8) & 255
            limb = ((rest >> 16) & ((1 << length)-1)) << offset
            assert limb < 1 << width
            decoded += limb << (width*index)
            rest >>= 16+length
        assert rest == 0 and decoded == old
        alt = f'(expand {width} {count} {hex(packed)})'
        if len(alt)<len(z):
            gain += len(z)-len(alt)
            selected += count
            changed += 1
            compact.update(shared.replace(' '+z+'\n',' '+alt+'\n').encode())
        else:
            compact.update(shared.encode())
    print(q,expected,before,after,before-after)
    print("expand",gain,fields,selected,changed)
print(digest.hexdigest())
print(compact.hexdigest())
