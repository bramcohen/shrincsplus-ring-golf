"""Validate the archived queue records for the thirty calibration inputs."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import csv,re,sys
root = Path(sys.argv[1])
total = Counter()
digest = sha256()
for sample in ('Calibration','Extra'):
    with Path(__file__).with_name(f'Reader{sample}2752.tsv').open() as f:
        records = list(csv.DictReader(f,delimiter='\t'))
    for r in records:
        n = r['module'] if 'module' in r else 'Uniform2752Reader'+r['suffix']
        log, = root.glob('*'+r['stamp']+'-*/'+n+'.log')
        line, = [s.split('\t') for s in (log.parent/'MANIFEST.tsv').read_text().splitlines()
                 if s.startswith(n+'\t')]
        src = log.with_suffix('.lean').read_bytes()
        assert line[2] == r['sha256'] == sha256(src).hexdigest() and line[4]=='build'
        assert log.with_suffix('.trace').read_text().strip() == line[3]
        assert log.with_suffix('.olean').stat().st_size > 0
        text = log.read_text()
        assert not re.search('error:|sorryAx|abnormally|memory_exception|excessive memory|non-zero',text)
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
        for k,v in reports:
            assert set(v.replace(',',' ').split()) <= {'propext','Quot.sound','Classical.choice'}
        independent = re.findall(r"'([^']+)' does not depend on any axioms",text)
        cmds = re.findall(r'(?m)^#print axioms (\S+)',src.decode())
        assert not independent and len(cmds)==len(reports)
        for cmd,(name,_) in zip(cmds,reports):
            assert name==cmd or name.endswith('.'+cmd), (name,cmd)
        total['files'] += 1
        total['thm'] += int(r['thm'])
        total['commands'] += len(cmds)
        total['reports'] += len(reports)
        total['independent'] += len(independent)
        total['with_reports'] += bool(reports or independent)
        digest.update(sha256(log.read_bytes()).digest())
        if cmds or reports or independent:
            print(n,r['thm'],len(cmds),len(reports),len(independent))
print(total,digest.hexdigest())
assert digest.hexdigest() == 'ee4015b304ab129d73b45cbcab0e27877db5667b861cca4f31f1627e141d8f36'
