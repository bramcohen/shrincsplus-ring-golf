"""Regroup the generated chain files into one module per stage plus the endpoint."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re
import sys

src,out = map(Path,sys.argv[1:3])
out.mkdir()
prefix = 'Uniform2754PairedLowMaskRun'
suffix = 'Closed2752'
manifest = []
totals = Counter()
for done in sorted(src.glob(prefix+'*Done'+suffix+'.lean')):
    stem = done.stem.removesuffix('Done'+suffix)
    q = int(stem.removeprefix(prefix))
    def read(t):
        return (src/(stem+t+suffix+'.lean')).read_text()
    def emit(t,text):
        name = (stem+t+suffix).replace('MaskRun','WidthRun')
        text = text.replace('MaskRun','WidthRun').replace('MaskReplay','WidthReplay')
        data = text.encode()
        with (out/(name+'.lean')).open('xb') as f:
            f.write(data)
        manifest.append(f'{sha256(data).hexdigest()} {name}\n')
        totals['bytes'] += len(data)
        totals['reductions'] += text.count('decide +kernel')
        totals['reports'] += text.count('#print axioms')
        assert text.count('#print axioms')==text.count('theorem ')
    final = read('Done')
    for b in range(10,1,-1):
        tag = 'B'+str(b)
        base = read(tag)
        stage = 'MaskRun'+str(q)+tag
        ns = 'Alias29.PairLite.Tape.P1.Compact.'+stage
        w = read(tag+'W') if q==17 else base
        body = 'import ShrinkMaskCut2752\n'+base.split('def result :=')[0]
        body += 'def result :='+base.split('def result :=')[1].splitlines()[0]+'\n'
        body += re.search(r'^theorem wideFits .*',w,re.M)[0]+'\n#print axioms wideFits\n'
        body += f'''theorem broadOK : wideTest {q} raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
'''
        for f in sorted(src.glob(stem+tag+'X?'+suffix+'.lean')):
            text = f.read_text()
            lo,n = re.search(r'test raw offers (\d+) (\d+) = true',text).groups()
            body += re.search(r'^theorem fits.*',text,re.M)[0]+f'''
#print axioms fits{lo}
theorem part{lo} : test raw offers {lo} {n} = true :=
  MaskColumns.slice_of_fits fits{lo} (by decide)
#print axioms part{lo}
'''
        cases = final.split('namespace '+stage+'\n')[1].split('  intro i\n')[1].split('#print axioms below')[0]
        cases = cases.replace('i.val','x').replace('cut part','MaskColumns.fits_at fits')
        body += '''theorem digits : coherentCheck offers = true := by
  apply MaskColumns.coherent_of_fits (mask := mask) (B := raw)
  intro x hx
'''+cases+'#print axioms digits\nend '+ns+'\n'
        emit(tag,body)
    heads = re.findall(r'^import (\w+)',final,re.M)
    heads = [d for d in heads if not d.startswith(stem)]+[stem+'B2'+suffix]
    opens = ''
    for tag in ['B2Open','B2At16','B2At32','B2At64']:
        if (src/(stem+tag+suffix+'.lean')).exists():
            opens += re.sub(r'^import .*\n','',read(tag),flags=re.M)
    assert opens.count('theorem at')==3
    emit('Done',''.join('import '+d+'\n' for d in heads)+opens+
         re.sub(r'^import .*\n','',final,flags=re.M))
print(len(manifest),totals,sha256(''.join(sorted(manifest)).encode()).hexdigest())
