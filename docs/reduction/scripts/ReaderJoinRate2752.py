"""Replay the FullScope paper formula against written section-four citations."""
from collections import Counter
from pathlib import Path
import csv,io,re,subprocess,tarfile

def git(*args):
    return subprocess.check_output(['git',*args])
def records(file):
    return list(csv.DictReader(Path(file).read_text().splitlines(),delimiter='\t'))
rows=[[x.strip() for x in l.split('|')[1:-1]]
      for l in git('show','077168a8b:docs/reduction/StepCensus2752.md').decode().splitlines()
      if re.match(r'^\| 4\.\d',l)]
parents={r[2] for r in rows}
sizes={r['file']:r for r in records(Path(__file__).with_suffix('.tsv'))}
with tarfile.open(fileobj=io.BytesIO(git('archive','113930c70',
        'src/ReaderMeasure*.lean','src/ReaderInstalled*.lean'))) as files:
    src={f.name[4:]:files.extractfile(f).read() for f in files if f.isfile()}

for group in ['Measure','Installed']:
    sample=[r for r in rows if r[3]=='5' and r[7].startswith('Reader'+group)
            and '113930c70' in r[7]]
    d=Counter()
    layout=raw=0
    for name,b in src.items():
        if not any(name[:-5] in r[7] for r in sample):
            continue
        record=sizes.pop(name)
        assert int(record['orig'])==len(b)
        raw+=len(b)
        layout+=int(record['indent'])
        d.update(re.findall(rb'(?m)^(?:private )?(theorem|def|abbrev|structure) ',b))
    levels=Counter((r[6],r[0] in parents) for r in sample)
    units=bytes_est=0
    for (level,join),n in levels.items():
        factor=.5 if join else 1
        units+=n*factor
        bytes_est+=n*round({'S':504,'M':781}[level]*factor)
    print(group,format(units,'g'),bytes_est,layout,sum(d.values()))
    print(group,levels,d,units,bytes_est,raw,layout,sum(d.values()))
assert not sizes
