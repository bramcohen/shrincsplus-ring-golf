"""Verify all W22 signer and written clauses against the scoped source and W20 overlay."""
from collections import Counter, defaultdict
from hashlib import sha1, sha256
from pathlib import Path
import csv
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
MAIN = '7eb47ddebe0ef098ff0499388ae765d7e6012c25'
W22 = '17a7637b3f86ed378bbd97687202fb3b5bcf5a8f'
PIN = '3ad7f2a43c69674b7e5419c7a5b88b8a6d04c57c'
OVERLAY = '95fea9e9b3ed481b8132d8c2c982e4cd7d2005bd'
EXTRA = {'SignLogSeekRootRows2752','SignLogStoreSite2752'}


def main(path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == '561d16af11a8c236069a500ff7fa3620b1036e4111dfaf5546048671c96880d6'
    rows = defaultdict(list)
    for mod,tag,blob,line,name,term,statement in csv.reader(data.decode().splitlines(),delimiter='\t'):
        if tag == 'S':
            continue
        assert re.fullmatch(r'[0-9a-f]{40}',blob) and re.fullmatch(r'\w+',mod)
        assert statement == f'({term}) = some {name}.res'
        rows[mod].append((tag,blob,int(line),name,term,statement))
    proc = subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,
                            stdin=subprocess.PIPE,stdout=subprocess.PIPE)

    def get(ref):
        proc.stdin.write((ref+'\n').encode())
        proc.stdin.flush()
        h,kind,n = proc.stdout.readline().split()
        value = proc.stdout.read(int(n))
        assert kind == b'blob' and proc.stdout.read(1) == b'\n'
        assert sha1(b'blob '+n+b'\0'+value).hexdigest() == h.decode()
        return h.decode(),value.decode()

    count = Counter()
    drift = set()
    pin_diff = []
    for mod, goals in sorted(rows.items()):
        file = ':src/'+mod+'.lean'
        source,output = (PIN,OVERLAY) if mod in EXTRA else (MAIN,W22)
        h,original = get(source+file)
        _,result = get(output+file)
        frozen,scope = get(goals[0][1])
        if h != frozen:
            drift.add(mod)
        integration,other = get(PIN+file)
        if integration != h:
            pin_diff.append(mod)
        commands = []
        restored = result
        for tag,blob,line,name,term,statement in goals:
            cmd = f'shrincs_block {name} := {term}'
            assert blob == frozen and scope.splitlines()[line-1] == cmd, (mod,line)
            commands.append(cmd)
            marker = f'abbrev {name}.res : Result := eval% (({term}).getD ⟨.init, .c 0, .fuel, 0, 0⟩)\n'
            theorem = f'theorem {name} : {statement} := Eq.refl (some {name}.res)\n'
            block = marker+theorem+f'#print axioms {name}\n'
            assert block in restored, (mod,name)
            restored = restored.replace(block,cmd+'\n',1)
            count[tag] += 1
        assert [l for l in original.splitlines() if l.startswith('shrincs_block ')] == commands,mod
        assert [l for l in other.splitlines() if l.startswith('shrincs_block ')] == commands,mod
        assert 'shrincs_block ' not in result and 'import Alias29RvTactic\n' not in result
        assert original.replace('import Alias29RvTactic\n','import Alias29RvPath\nimport Mathlib.Tactic.Eval\n') == restored,mod
    proc.stdin.close()
    assert proc.wait() == 0
    assert len(rows) == 82 and count == {'signer':374,'written':8}
    assert drift == {'SignHalfUpper2752','SignOfferZeroCode'}
    print('modules',len(rows),'goals',dict(count))
    print('scope differences',sorted(drift))
    print('integration differences',pin_diff)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main(Path(sys.argv[1]))
