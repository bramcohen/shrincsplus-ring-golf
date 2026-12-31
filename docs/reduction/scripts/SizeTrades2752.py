"""Byte scenarios on ResourceLedger S. Reads Git blobs, never invokes Lean."""
import base64
import csv
import hashlib
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

def git(*args):
    return subprocess.check_output(['git', *args])

def packed(nums):
    # Base85 uses printable ASCII excluding double quote and backslash.
    enc = bytearray()
    for k in nums:
        n = int(k,16)
        length = (n.bit_length()+7)//8
        enc.extend(length.to_bytes(2,'big'))
        enc.extend(n.to_bytes(length,'big'))
    blob = base64.b85encode(enc)
    assert b'"' not in blob and b'\\' not in blob
    decoded = base64.b85decode(blob)
    i=0
    for k in nums:
        size=int.from_bytes(decoded[i:i+2],'big')
        i+=2
        assert int.from_bytes(decoded[i:i+size],'big')==int(k,16)
        i+=size
    assert i==len(decoded)
    return len(blob)

def main(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']:int(r['bytes']) for r in csv.DictReader(data.decode().splitlines(),delimiter='\t') if r['origin']=='src'}
    residual=Counter()
    for m,n in sizes.items():
        if not re.search('FinalPProduct|Reader|Coupled|Keygen|Verif|Image|Sign|Interior|LateSum|WalkGuardGrid|Quiet|FinalPGuard|RimArithmetic|Chain|Paired|Ordinary|FinalP|Columns|Transport|Outside',m):
            residual[re.match('Alias[0-9]+[A-Z][a-z]+|[A-Z][a-z]+|.',re.sub('^Uniform275[24]','',m))[0]]+=n
    print('tracked residual',residual.most_common(12))
    alias = Counter()
    blobs = {}
    for ref in ['6263f64d0','cae8a714ff','315d20a4c','d4b7c89d3','7c68225eb','c62a59a2c']:
        for l in git('ls-tree','-rl',ref,'src/').splitlines():
            _,_,oid,n,name = l.split(maxsplit=4)
            m = name.decode()[4:-5]
            if m in sizes and int(n)==sizes[m]:
                blobs.setdefault(m,oid)
    print('size matched',len(blobs),sum(sizes[m] for m in blobs))
    counts = defaultdict(Counter)
    top = []
    product = 'Uniform2752FinalPProduct'
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for m,oid in sorted(blobs.items()):
            cat.stdin.write(oid+b'\n')
            cat.stdin.flush()
            assert int(cat.stdout.readline().split()[2])==sizes[m]
            x = cat.stdout.read(sizes[m])
            assert cat.stdout.read(1)==b'\n'
            # Omit headers from all estimates for local edge savings.
            x = re.sub(rb'^import [^\n]*\n',b'',x,flags=re.M)
            family = 'other'
            if m.startswith(product): family='product'
            if 'RimArithmetic' in m: family='rim'
            if re.fullmatch(product+r'Cell\d+_\d+Defs',m): family='defs'
            if re.fullmatch(product+r'Cell\d+_\d+Step.*',m): family='steps'
            if m in (product+'FullLowDefs',product+'EBankDefs','Alias29CachedRows'): family=m[len(product):] or m
            c = counts[family]
            c['files']+=1
            c['body']+=len(x)
            # Deliberately limited to standalone non-nested blocks.
            x,n = re.subn(rb'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n',b'',x,flags=re.M|re.S)
            c['clean']+=len(x)
            c['prints']+=sum(len(l) for l in x.splitlines(True) if l.startswith(b'#print axioms '))
            c['scope']+=sum(len(l) for l in x.splitlines(True) if l.startswith((b'namespace ',b'end ')))
            c['head']+=sum(len(l) for l in x.splitlines(True) if l.startswith((b'namespace ',b'open ',b'end ',b'set_option ')))
            if m.startswith(('Alias29Eval','Alias29CachedRows')):
                alias.update(re.findall(rb'0x[0-9a-fA-F]{40,}',x))
            if family=='defs':
                s=re.search(rb'^def rawRad.*?(?=^def radLeaf)',x,re.S|re.M)
                if s:
                    c['raw']+=len(s[0])
                    a=re.findall(rb'0x[0-9a-fA-F]+',s[0])
                    c['packed']+=packed(a)
                    c['hex']+=sum(map(len,a))
                    c['entries']+=len(a)
                    c['distinct']+=len(set(a))
                    c['dict']+=sum(map(len,set(a)))
            if family=='steps':
                rows=re.findall(rb'^private theorem [^\n]+:= by decide \+kernel\n',x,re.M)
                c['checks']+=len(rows)
                c['checkBytes']+=sum(map(len,rows))
            if len(x)>300000:
                nums=re.findall(rb'0x[0-9a-fA-F]+',x)
                top.append((m,len(x),len(nums),sum(map(len,nums)),packed(nums),x.count(b"(.node "),x.count(b"(.leaf ")))
        cat.stdin.close()
    for f,c in sorted(counts.items()):
        c['comments']=c['body']-c['clean']
        print(f,dict(c))
    print('total',dict(sum(counts.values(),Counter())))
    print('alias',sum(alias.values()),len(alias),sum(len(k)*v for k,v in alias.items()),sum(map(len,alias)),packed(alias))
    for t in top: print(*t)

if __name__=='__main__':
    main(Path(sys.argv[1]))
