"""Check the archived C and E observations cited in ReaderSplitAudit2752."""
from pathlib import Path
from hashlib import sha256, sha1
import re
import sys

jobs = [
    '20261230T145210-opus-h1-readerkf1-r',
    '20261230T171115-bramcohen-w11-reader-land-r',
    '20261230T175037-primary-h1menu15',
    'P-20261230T032701-primary-capsplit3',
    'P-20261231T022447-primary-w8land3',
    'P-20261231T031654-primary-lcbase1',
    'P-20261231T034501-primary-cwcut2',
]
pins = {
    'C': ('428dbc31aadd015b912c97339ceb924ae53d2cae','e7874b4dcc90d22b8ec92a6dba54d0cd'),
    'E': ('7941249fbbbe2e952de646177271e6176159e5ad','95a8eb3d5b73d552b90767a0cc23ce97'),
}
root = Path(sys.argv[1])
digest = sha256()
for suffix,(blob,trace) in pins.items():
    name = 'Uniform2752FinalPProductScalarCells'+suffix
    for j,job in enumerate(jobs[:6] if suffix=='C' else jobs):
        p = root/job
        line, = [s.split('\t') for s in (p/'MANIFEST.tsv').read_text().splitlines()
                 if s.startswith(name+'\t')]
        source = (p/(name+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(source)+source).hexdigest()==blob
        assert line[2:5]==[sha256(source).hexdigest(),trace,'build']
        data = (p/(name+'.log')).read_bytes()
        digest.update(sha256(data).digest())
        text = data.decode()
        times, = re.findall(r'([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys\s+(\d+)\s+maximum resident set size',text)
        assert int(times[-1]) > 8000000000
        errors = re.findall(r'Cells'+suffix+r'\.lean:(\d+):\d+: error:',text)
        probes = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
        output = p/(name+'.olean')
        count = {0:10,2:8,3:4}.get(j,0) if suffix=='C' else 0
        assert len(errors)==count==text.count('(kernel) excessive memory consumption detected')
        if count:
            for b,pos in enumerate(errors,1):
                assert int(pos)==6105+3*b
                assert source.decode().splitlines()[int(pos)-3]==f'theorem blk{b}_ok_26_16 :'
            assert not output.exists() and len(probes)==23
            bad = [k for k,v in probes if 'sorryAx' in v]
            assert len(bad)==3 and all(k.endswith('_26_16') for k in bad)
            state = 'block'
        elif suffix=='C' and j==5:
            assert not re.search(r'error:|sorry|memory_exception|abnormally|non-zero',text)
            assert output.stat().st_size == 2809864
            assert (p/(name+'.trace')).read_text().strip()==trace
            assert len(probes)==23 and len(set(k for k,v in probes))==23
            for k,v in probes:
                expected = {'propext','Quot.sound'}
                if '.cellScalar_ok_' not in k:
                    expected.add('Classical.choice')
                assert set(v.replace(',',' ').split())==expected
            state = 'built'
        else:
            assert 'memory_exception' in text and 'interpreter' in text
            assert not output.exists() and not probes
            state = 'interpreter'
        print(suffix,j,state,count,*times)
print(digest.hexdigest())
assert digest.hexdigest() == '99e168eda91a8dd27b5ec5e07226017466881e327bb8a3309de0b6b66725dcd4'
