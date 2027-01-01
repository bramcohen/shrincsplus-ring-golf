"""Replay the finite loop counts and the selector support in ScalarSplit2752."""
import re
import subprocess
from collections import Counter

expected = {
    'C': [(8,16),(11,16),(13,32),(16,16),(18,32),(21,16),(23,32),(26,16)],
    'E': [(9,32),(12,16),(14,32),(17,16),(19,32),(22,16),(24,32),(27,16)],
}

def cost(q):
    rows = dots = pairs = radii = products = 0
    for b in range(11):
        for k in range(q+1):
            n = q-k
            rows += 1
            for w in range(n+1):
                dots += (q+1)*(n+1)
                for i in range(w+1):
                    pairs += (n+1)*(n-w+1)
            if k <= 8:
                for m in range(n+1):
                    radii += 1
                    products += k+m+1
    return rows,dots,pairs,radii,products

for suffix,cells in expected.items():
    ref = f'1c37db3f2:src/Uniform2752FinalPProductScalarCells{suffix}.lean'
    src = subprocess.check_output(['git','show',ref],text=True)
    assert [(int(q),int(u)) for q,u in re.findall(r'^def valT_(\d+)_(\d+) ',src,re.M)] == cells
    sections = re.split(r'^theorem ',src,flags=re.M)[1:]
    names = {s.split()[0] for s in sections}
    assert len(names)==len(sections)
    decisions = Counter(s.split()[0] for s in sections for _ in re.finditer(r'decide \+kernel',s))
    probes = Counter(re.findall(r'^#print axioms (\S+)',src,re.M))
    checks = ['seed_ok',*[f'blk{b}_ok' for b in range(11)],'root_ok','rad_ok']
    joins = ['blk_all_ok','cellScalar_ok','fullRadius']
    required = Counter(f'{name}_{q}_{u}' for q,u in cells for name in checks)
    assert decisions == required and decisions.total()==112
    assert names == set(required) | {f'{name}_{q}_{u}' for q,u in cells
                                      for name in joins+(['scalarRootBound'] if q>8 else [])}
    assert probes == Counter(name for name in names if name.startswith(('cellScalar_ok_', 'fullRadius_', 'scalarRootBound_')))
    print(suffix,'theorems',len(names),'decisions',decisions.total(),'reports',probes.total())
    counts = [cost(q) for q,u in cells]
    print(suffix,*map(sum,zip(*counts)))
    assert counts[-1] == {'C':(297,2058210,6571719,2277,36102),
                          'E':(308,2375912,7822199,2376,38874)}[suffix]
    print(suffix,'last',*counts[-1])

# Compare actual ordered summand indices, including a test outside w <= N.
for n in range(28):
    for w in range(n+2):
        for m in range(n+2):
            pairs = [(i,j) for i in range(w+1) for j in range(max(0,n-w)+1) if i+j==m]
            diag = [(i,m-i) for i in range(w+1) if i<=m and m-i<=max(0,n-w)]
            assert pairs == diag
n=27
print('last row',sum((w+1)*(n-w+1) for w in range(n+1))*(n+1),
      sum(w+1 for w in range(n+1))*(n+1))
