"""Rebuild adaptive endpoints from private Lean source. Pass source, output and support numbers."""
import ast
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys

source, out = map(Path, sys.argv[1:3])
out.mkdir(parents=True, exist_ok=True)
prefix = 'Uniform2754RimArithmeticScaleAdaptive'


def generate(n):
    old = prefix+'Support'+n
    new = prefix+'Compact'+n
    data = (source/(old+'.lean')).read_bytes()
    t = data.decode()
    hist = {k: ast.literal_eval(v) for k,v in re.findall(r'private def ([de]\d+) .*? := (.*)',t)}
    left = dict(re.findall(r'private def left(\d+).*? := (.*)',t))
    right = dict(re.findall(r'def right(\d+).*? := (.*)',t))
    assert left.keys() == right.keys()
    count = 0
    for k,v in left.items():
        vals = Counter()
        for d,e in re.findall(r'\((d\d+),(e\d+)\)',v):
            for i,x in hist[d]:
                for ((a,b),j),y in hist[e]:
                    vals[((min(a,b),max(a,b)),i+j)] += x*y
        rows = sorted((key,x) for key,x in vals.items() if x)
        assert rows == ast.literal_eval(right[k]), (n,k)
        count += len(rows)
    body, changes = re.subn(r'^(def right(\d+) : Endpoints := ).*$',
                            r'\1eval% ShrinkEndpoints2752.build left\2',t,flags=re.M)
    assert changes == len(left) > 0
    body = 'import ShrinkEndpoints2752\n'+body.replace('set_option profiler true in\n','')
    body = body.replace('#print axioms routes_ok','#print axioms order_ok\n#print axioms routes_ok')
    (out/(new+'.lean')).write_text(body)
    print(n,hashlib.sha256(data).hexdigest(),hashlib.sha256(body.encode()).hexdigest(),
          len(data),len(body.encode()),len(left),count)
    if n not in ('900','503'):
        return
    ns = t.splitlines()[2].rsplit('.',1)[0]
    goal = re.search('theorem routes_ok : (.*) routes :=',t)[1]
    audit = 'import '+old+'\n'+body.replace('.Support'+n,'.Trial'+n)
    audit += f'''
{ns}.Audit{n}
set_option maxHeartbeats 60000000
set_option maxRecDepth 40000
theorem sameRoutes : Trial{n}.routes = Support{n}.routes := rfl
theorem original : {goal} Support{n}.routes := by
  rw [← sameRoutes]
  exact Trial{n}.routes_ok
#print axioms sameRoutes
#print axioms original
end {ns[10:]}.Audit{n}
'''
    (out/('ShrinkEndpointsAudit'+n+'2752.lean')).write_text(audit)


for number in sys.argv[3:]:
    generate(number)
