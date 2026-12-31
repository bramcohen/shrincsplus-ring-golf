"""Audit printed theorem names in the historical reader work. No Lean invocation."""
from collections import Counter
import re
import subprocess

def git(*args):
    return subprocess.check_output(['git', *args]).decode()

head = '113930c70915d27987adb075cce456f6b809adfa'
fields = 'a3c9c42c1bef0b84ffcf1f5d21c381bf0d74a860'
paths = set()
for base, tip in [('6292c654c',head), ('96265cbd8',fields)]:
    paths.update(git('log','--first-parent','--no-merges','--format=','--name-only',
                     base+'^..'+tip,'--','src/*lean').splitlines())
assert len(paths)==159
assert not git('diff','--name-only',fields,head,'--','src/ReaderFields*')
stats = Counter()
for path in sorted(paths):
    text = git('show',head+':'+path)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide|implemented_by|elab|macro|syntax|notation|skipKernelTC)\b',text), path
    ns = []
    known = {}
    seen = Counter()
    for line in text.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line in ('noncomputable section','section'):
            ns.append('')
        elif line=='end' or line.startswith('end '):
            assert ns.pop()==line[3:].strip(), (path,line)
        elif m:=re.match(r'^(?:private |noncomputable )?(theorem|lemma|def|abbrev) ([^\s:(]+)',line):
            name='.'.join([s for s in ns if s]+[m[2]])
            assert name not in known
            known[name]=m[1]
        elif line.startswith('#print axioms '):
            scopes=[s for s in ns if s]
            candidates=['.'.join(scopes[:i]+[line.split()[2]]) for i in range(len(scopes)+1)]
            hits=[c for c in candidates if c in known]
            assert len(hits)==1,(path,line)
            seen[hits[0]]+=1
            stats[known[hits[0]]]+=1
    assert not ns and all(n==1 for n in seen.values())
    assert all(seen[name] for name,kind in known.items() if kind in ('theorem','lemma')),path
    assert sum(k in ('theorem','lemma') for k in known.values())==len(re.findall(r'\b(?:theorem|lemma)\b',text)), path
print(len(paths),stats)
