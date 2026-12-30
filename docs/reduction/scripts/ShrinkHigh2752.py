"""Produce high sheet candidates, standalone checks and separate comparisons."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re
import sys

root,dest = map(Path,sys.argv[1:3])
dest.mkdir()
tags = sys.argv[3:] or ['Q30B10','Q30B9']
prefix = 'Uniform2754PairedHigh'
namespace = 'Alias29.PairLite.Tape.P2Kernel.Tile.'
manifest = []
sizes = Counter()
options = '''set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false
'''
def emit(name,s,kind):
    data = s.encode()
    with (dest/(name+'.lean')).open('xb') as f:
        f.write(data)
    manifest.append(f'{sha256(data).hexdigest()} {name}\n')
    sizes[kind] += len(data)
    sizes['reports'] += s.count('#print axioms')

def rename(s):
    s = re.sub(r'^import (Uniform2754PairedHighQ\w+)$',r'import \1Closed2752',s,flags=re.M)
    return re.sub(r'\bQ(?=\d+B\d+)', 'ClosedQ',s)

def reports(s):
    names = re.findall(r'^theorem (\w+)',s,re.M)
    for t in names:
        if '#print axioms '+t+'\n' not in s:
            s = s.replace('\nend '+namespace,'\n#print axioms '+t+'\nend '+namespace)
    assert len(names)==s.count('#print axioms')
    return s

for q in sorted(set(int(t[1:3]) for t in tags)):
    gen = f'Uniform2754ChainCompactHighQ{q}Closed2752'
    gn = namespace+'Compact.ClosedGenerated'
    head = f'import Uniform2754ChainCompactHighFast\nnamespace {gn}\n'+options
    for t in tags:
        if not t.startswith('Q'+str(q)):
            continue
        b,u = re.fullmatch(r'Q\d+B(\d+)(?:U(\d+))?',t).groups()
        b = int(b)
        prev = f'Q{q}B{b+1}'
        assert b==10 or prev in tags[:tags.index(t)]
        source = f'terminal {q}' if b==10 else f'output {b+1} s{prev}'
        head += f'def s{t} : Sheet := (eval% buildFast {u or 16} {b} {q} {10 if q==44 else 8} ({source}))\n'
    emit(gen,head+f'end {gn}\n','generator')

for t in tags:
    mod = prefix+t
    gen = f'Uniform2754ChainCompactHighQ{t[1:3]}Closed2752'
    ns = namespace+'Closed'+t
    s = (root/(mod+'Data.lean')).read_text()
    sizes['old'] += len(s.encode())
    n = 6 if 'B1U' in t else 54
    assert s.count('  | _ => 0')==2
    assert list(map(int,re.findall(r'^  \| (\d+) =>',s,re.M)))==list(range(n))+list(range(6))
    sheet = 'Compact.ClosedGenerated.s'+t
    data = rename(s[:s.index('def localWords')]).replace('Uniform2754PairedHighTailCap',gen)
    data += f'''def localWords (i : Nat) := {sheet}.1[i]?.getD 0
def tailWords (i : Nat) := {sheet}.2.1[i]?.getD 0
def wideWord := {sheet}.2.2

'''
    data += rename(s[s.index('def output'):])
    emit(mod+'DataClosed2752',data,'data')
    audit = f'''import {mod}DataClosed2752
import {mod}Data
import ShrinkHighRange2752
namespace {ns}
{options}
theorem sheet_eq : {sheet} = ((List.range {n}).map {t}.localWords,
    (List.range 6).map {t}.tailWords, {t}.wideWord) := by
  apply beq_iff_eq.mp
  decide +kernel

theorem local_eq : localWords = {t}.localWords := by
  unfold localWords
  rw [sheet_eq]
  exact HighRange.read_range {n} _ (fun i => by rfl)

theorem tail_eq : tailWords = {t}.tailWords := by
  unfold tailWords
  rw [sheet_eq]
  exact HighRange.read_range 6 _ (fun i => by rfl)

theorem wide_eq : wideWord = {t}.wideWord := by
  unfold wideWord
  rw [sheet_eq]

theorem output_eq : output = {t}.output := by
  unfold output {t}.output
  rw [local_eq, wide_eq] <;> rfl

theorem tails_eq : tails = {t}.tails := by
  unfold tails {t}.tails
  rw [tail_eq] <;> rfl
end {ns}
'''
    emit(mod+'AuditClosed2752',reports(audit),'audit')
    for suffix in ['Wide']+['K'+str(j) for j in range(6)]+['Joined']:
        path = Path('src',mod+suffix+'.lean')
        if path.exists():
            s = path.read_text()
            sizes['oldchecks'] += len(s.encode())
        else:
            assert suffix=='Joined'
            start = 'namespace '+namespace+t+'\n'
            end = 'end '+namespace+t
            bundle, = [p.read_text() for p in Path('src').glob(prefix+'Bundle*.lean') if start in p.read_text()]
            s = ''.join(l+'\n' for l in bundle.splitlines() if l.startswith('import ') and
                        (not l.startswith('import '+prefix+'Q') or l.startswith('import '+mod)))
            s += start+bundle.split(start)[1].split(end)[0]+end+'\n'
            sizes['oldchecks'] += len(s.encode())
        emit(mod+suffix+'Closed2752',reports(rename(s)),'checks')
print(len(manifest),sizes,sha256(''.join(sorted(manifest)).encode()).hexdigest())
