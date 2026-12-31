"""Compare the signed combined change with the conditional charges by source name."""
import re
import subprocess
from pathlib import Path

base = '3e604e076ef0fd7f7ba26669eb44325680d6e0f3'
trial = '228a314def3f75e5450d9309f94208e4b0ba7dad'

def sizes(ref):
    rows = subprocess.check_output(['git','ls-tree','-lr',ref,'--','src'],text=True)
    return {Path(f).stem:int(n) for line in rows.splitlines()
            for _,_,_,n,f in [line.split(maxsplit=4)] if re.fullmatch(r'src/\w+\.lean',f)}

a,b = sizes(base),sizes(trial)
paths = subprocess.check_output(['git','diff','--name-only',base,trial,'--','src'],text=True)
changed = {Path(f).stem for f in paths.splitlines()}
assert len(changed) == 108 and len(changed & a.keys()) == 56
assert set(a) <= set(b)
legacy = {n for n in a if re.fullmatch(r'Alias29M?Eval\d+',n)}
assert len(legacy)==142 and legacy.isdisjoint(changed)
groups = [
    ('Front',803664,182401,r'Uniform2752InteriorBand.*|(?:AggregateReplay|BinDifferences|MinimalReplay|ImageStreamCodec)2752'),
    ('Images',120362,51665,r'Alias29Images|(?:SignImage|SignerPayloadBlocks|ImageStreamFields|ImageStreamChunks)2752'),
    ('Alphabet',12481,3448,r'Alias29Alphabet|AlphabetRuns2752'),
    ('Warm',23319,11686,r'WarmPolicyData2752'),
    ('Header',17155,9995,r'Alias29HeaderTickets'),
    ('Cache',261834,29956,r'Alias29CachedRows|CacheSlice.*'),
]
seen=set()
credit=spent=raw=0
for label,price,expected,pattern in groups:
    names={n for n in changed if re.fullmatch(pattern,n)}
    assert names and seen.isdisjoint(names)
    seen.update(names)
    new=sum(b[n] for n in names)
    old=sum(a.get(n,0) for n in names)
    print(label,len(names),old,price,new,price-new)
    assert new==expected
    raw+=old
    credit+=price
    spent+=new
assert seen==changed
print('written',raw,spent,raw-spent)
print('historical evaluators',len(legacy),sum(a[n] for n in legacy))
print('projected',credit,spent,credit-spent,35357969-credit+spent,1803537-credit+spent)
assert credit-spent == 949664

parent = '1b6c2425612319496d2788a0e18fea44dd1d123e'
retained = 'c1b519f4ad8e1715140b167469a9dea5e8d760b2'
transport = {'Uniform2752InteriorBandTransportCheck' + suffix for suffix in ('','G')}
callers = {'Uniform2752RetainedTransport' + suffix
           for suffix in ['Check','All'] + ['Rows'+str(i) for i in (1,2,3,4,5,8,13,20,33)]}

def blob(ref,n):
    return subprocess.check_output(['git','show',f'{ref}:src/{n}.lean'])

for n in transport:
    assert blob(parent,n)==blob(base,n)
for n in transport | {'ImageStreamCodec2752'}:
    assert blob(retained,n)==blob(trial,n)
for n in callers:
    old_text=blob(parent,n)
    new_text=blob(retained,n)
    if n.endswith('All'):
        assert new_text.count(b'#print axioms ')==14
        new_text=re.sub(rb'\n(?:#print axioms \w+\n){14}',b'',new_text)
    assert old_text==new_text,n
print('matched retained callers',len(callers))

if __name__ == '__main__':
    import sys
    if len(sys.argv)>1:
        from contextlib import redirect_stdout
        from io import StringIO
        import runpy
        with redirect_stdout(StringIO()):
            d=runpy.run_path(sys.argv.pop())
        old=changed & a.keys()
        print('not in inventory',sorted(old-d['before']))
        print('legacy roots', sorted(legacy & d['roots']))
        print('legacy parents',sorted(n for n in d['before'] if legacy & d['g'][n]))
        print('directly issued',sorted(old & d['roots']))
        targets='Uniform2752RetainedFrontWalk Uniform2752InteriorBandRatesCheck WarmPolicy2752 Alias29HeaderAll Alias29HeaderBill Alias29Images SignImage2752 Alias29CachedRows Alias29ReadBlock Alias29IntegerBase'.split()
        print('unlisted',set(targets)-d['before'])
        covered=set()
        for t in targets:
            if t in d['before']:
                s=d['closure']({t}) & old
                print(t,len(s),len(s-covered))
                covered.update(s)
        print('missed',sorted(old-covered))
        assert old <= d['before']
        assert not legacy & d['roots']
        assert {n for n in d['before'] if legacy & d['g'][n]} == {'Alias29CachedRows'}
        assert len(covered) == 54
        assert old-covered == transport
        assert old <= covered | d['closure']({'Uniform2752RetainedTransportAll'})
        for n in sorted(transport | callers):
            assert (Path(sys.argv[1])/'hand-src'/(n+'.lean')).read_bytes() == blob(parent,n)
        print('frozen transport files matched',len(transport | callers))
