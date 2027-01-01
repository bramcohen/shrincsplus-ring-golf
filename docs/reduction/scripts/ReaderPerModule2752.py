"""Reconcile the timed sample against the project minifier inventory."""
import sys,csv
from pathlib import Path
from hashlib import sha256
b=Path(sys.argv[1]).read_bytes()
digest=sha256(b).hexdigest()
fixup='08a46de578ccc52453a146e0b6508a4955ddfa2bf3770a57e4aa3575f1b2fbdc'
assert digest in {fixup,
                  '2dc76993f1a6d0f5b3996d65f1b9aef3df63cda49fa9963b770cce7d545ef1ae',
                  '58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71'}
rows=list(csv.DictReader(b.decode().splitlines(),delimiter='\t'))
assert len(rows)==10195
folder=Path(__file__).parent
sample=list(csv.DictReader((folder/'ReaderCalibration2752.tsv').open(),delimiter='\t'))
names={'Uniform2752Reader'+r['suffix'] for r in sample}
assert len(names)==24 and not names.intersection(r['module'] for r in rows)
assert not any(r['module'].startswith(('Reader','Uniform2752Reader')) for r in rows)
local=list(csv.DictReader((folder/'ReaderCalibrationLayout2752.tsv').open(),delimiter='\t'))
assert {r['file'].removesuffix('.lean') for r in local}==names
passes=['comments','docs','trail','blank','indent']
def totals(rs,keys):
    return [sum(int(r[k]) for r in rs) for k in keys]
a=totals(local,['orig']+passes)
base='after_dead_rewire_fixup' if digest==fixup else 'after_dead_and_import_rewire'
control=[r for r in rows if r['module'].startswith('Uniform2752') and int(r[base])]
c=totals(control,[base]+['after_'+p for p in passes])
print(len(local),a,a[-1]/a[0])
print(len(control),c,c[-1]/c[0],round(a[0]*c[-1]/c[0]))
extra=list(csv.DictReader((folder/'ReaderExtraLayout2752.tsv').open(),delimiter='\t'))
allnames={r['file'].removesuffix('.lean') for r in local+extra}
assert len(allnames)==30 and allnames.isdisjoint(r['module'] for r in rows)
print(digest, len(allnames), totals(local+extra,['orig']+passes))
