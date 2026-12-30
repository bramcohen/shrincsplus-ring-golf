"""Generate the paired-run proofs using the checked B2 mask transcript."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

root, picks, out = map(Path,sys.argv[1:4])
assert sha256(picks.read_bytes()).hexdigest() == '49441b1542a4f6e1318f9d1953f229f045e52fa6521541bc955800b70a74dd3e'
mask = {(int(q),int(b)):m for q,b,n,m in map(str.split,picks.read_text().splitlines())}
out.mkdir()
prefix = 'Uniform2754PairedLow'
run = prefix+'Run'
profile = prefix+'Profile'
totals = Counter()
manifest = []
for q in map(int,sys.argv[4:] or range(7,29)):
    todo = [run+str(q)+'Done']
    seen = set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        assert re.fullmatch(run+str(q)+r'(Done|B\d+(?:W|X\d|Open|At\d+)?)',m)
        parent = re.fullmatch(run+str(q)+r'B(\d+)',m)
        file = (root if parent else Path('src'))/(m+'.lean')
        text = file.read_text()
        totals['original'] += file.stat().st_size
        for dep in re.findall(r'^import (\w+)',text,re.M):
            if dep.startswith(run):
                todo.append(dep)
                text = text.replace('import '+dep+'\n','import '+dep.replace(run,prefix+'MaskRun')+'Closed2752\n')
            elif dep.startswith(profile):
                text = text.replace('import '+dep+'\n','import '+dep+'Closed2752\n')
        if parent:
            b = int(parent[1])
            totals['oldparents'] += file.stat().st_size
            text = 'import ShrinkMaskColumns2752\n'+text[:text.index('def offers')] + text[text.index('def source'):]
            text = text.replace('def result',f'''def mask : Nat := {mask[q,b]}
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw {q}
def result''')
        text = re.sub(r'\bRun(?=\d)', 'MaskRun', text)
        text = re.sub(r'\bProfile(?=\d)', 'ClosedProfile', text)
        text = text.replace('.Uniform2754.PairedLow\n','.Uniform2754.PairedLow.MaskReplay\n')
        text = re.sub(r'^#print axioms .*\n','',text,flags=re.M)
        lines = []
        pending = None
        for line in text.splitlines():
            if pending and line.startswith(('theorem ','end ','def ')):
                lines.append('#print axioms '+pending)
                pending = None
            if line.startswith('theorem '):
                pending = line.split()[1]
            lines.append(line)
            if line.startswith('theorem broadOK '):
                lines += [f'theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*({q}+1)) = true := by decide +kernel',
                          '#print axioms wideFits']
            if line.startswith('theorem part'):
                lo,n = re.search(r'test raw offers (\d+) (\d+) = true',line).groups()
                lines += [f'theorem fits{lo} : MaskColumns.fitsSlice mask raw {lo} {n} = true := by decide +kernel',
                          f'#print axioms fits{lo}']
        assert pending is None
        text = '\n'.join(lines)+'\n'
        assert text.count('#print axioms') == text.count('theorem ')
        assert not re.search(r'\b(Run|Profile)\d',text)
        target = m.replace(run,prefix+'MaskRun')+'Closed2752'
        data = text.encode()
        with (out/(target+'.lean')).open('xb') as f:
            f.write(data)
        totals['new'] += len(data)
        totals['reports'] += text.count('#print axioms')
        if parent:
            totals['parents'] += len(data)
            totals['stages'] += 1
        manifest.append(f'{sha256(data).hexdigest()} {target}\n')
print(len(manifest),totals)
print(sha256(''.join(sorted(manifest)).encode()).hexdigest())
