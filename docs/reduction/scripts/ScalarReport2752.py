"""Read completed scalar1 queue artifacts. Always report all 19 target statuses."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

BASE = 'ef4b2500eb4d308cf51a2b24e04eb9c177b181bf'
PREFIX = 'Uniform2752FinalPProductScalar'
ROOT = Path(__file__).resolve().parents[3]
SAFE = {'propext', 'Classical.choice', 'Quot.sound'}


def expected():
    manifest = subprocess.check_output(['git','show',BASE+':docs/reduction/ScalarPieces2752.md'],
                                       cwd=ROOT).decode()
    data = re.findall(r'^([0-9a-f]{64}) src/('+PREFIX+r'\w+)\.lean$', manifest, re.M)
    if len(data) != 19:
        raise ValueError('missing source fingerprints')
    return data


def analyze(text, probes):
    failures = []
    times = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', text)
    rss = re.findall(r'(\d+)\s+maximum resident set size',text)
    if len(times)!=1 or len(rss)!=1:
        failures.append('timing')
    if any(int(r)>=8000000000 for r in rss):
        failures.append('RSS')
    if re.search(r'terminated abnormally|memory_exception|uncaught exception|error:|error\(|\bsorryAx\b|out of memory', text, re.I):
        failures.append('error')
    results = re.findall(r"'[^'\n]+' (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])",text)
    names = [x.split("'")[1].split('.')[-1] for x in results]
    if not probes or Counter(names) != Counter(probes):
        failures.append('probes')
    for x in results:
        if 'depends on axioms:' in x:
            axioms = set(a.strip() for a in x.split('[')[1].split(']')[0].split(','))
            if axioms-SAFE:
                failures.append('axioms')
    return failures, times, rss, results


def main(job):
    with (job/'MANIFEST.tsv').open() as f:
        rows = {r['module']:r for r in csv.DictReader(f,delimiter='\t')}
    success = bool(re.search(r'^built \d+ failed 0 .* private 0$',(job/'build.out').read_text(),re.M))
    for digest, name in expected():
        try:
            row = rows[name]
            def read(ext):
                return (job/(name+'.'+ext)).read_bytes()
            data = read('lean')
            probes = re.findall(r'^#print axioms (\w+)$',data.decode(),re.M)
            failures,times,rss,results = analyze(read('log').decode(errors='replace'),probes)
            if row['state'] != 'build':
                failures.append(row['state'])
            if row['sha256'] != digest or sha256(data).hexdigest()!=digest:
                failures.append('source')
            if not row['trace'] or read('trace').decode().strip()!=row['trace']:
                failures.append('trace')
            olean = job/(name+'.olean')
            if not olean.is_file() or not olean.stat().st_size:
                failures.append('olean')
            for line in results:
                print(line)
            print(name, ','.join(failures) or 'OK', 'real/user/sys',times,'RSS',rss,
                  'probes',len(results),'trace',row['trace'],'sha256',digest)
            if failures:
                success = False
        except (KeyError,OSError,UnicodeError) as exc:
            print(name,'incomplete',exc)
            success = False
    if not success:
        raise SystemExit('incomplete or failed scalar trial')
    print('passed 19 targets')


def test():
    if not __debug__:
        raise RuntimeError('assertions required')
    log = ("'A.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
           "'A.bar' does not depend on any axioms\n"
           "5.65 real 4.52 user 0.03 sys\n7999999999 maximum resident set size")
    def flags(t):
        return analyze(t,['foo','bar'])[0]
    assert not flags(log)
    assert 'RSS' in flags(log.replace('7999999999','8000000000'))
    assert 'error' in flags(log+'\nmemory_exception')
    assert 'probes' in flags(log.replace('A.bar','A.foo'))
    assert 'axioms' in flags(log.replace('propext','unknown'))
    assert 'timing' in flags(log+log)
    count = 0
    sources = {}
    for digest, name in expected():
        data = subprocess.check_output(['git','show',BASE+':src/'+name+'.lean'],cwd=ROOT)
        assert sha256(data).hexdigest()==digest
        sources[name] = data.decode()
        count += len(re.findall(rb'^#print axioms (\w+)$',data,re.M))
    assert count == 308
    for suffix, total in [('C',143), ('E',144)]:
        parent = sources[PREFIX+'Cells'+suffix]
        keys = re.findall(r'^theorem fullRadius_(\d+_\d+) ', parent, re.M)
        family = parent+''.join(sources[PREFIX+'Piece'+k] for k in keys)
        decl = re.findall(r'^theorem (\w+) ', family, re.M)
        probes = re.findall(r'^#print axioms (\w+)$', family, re.M)
        assert len(keys) == 8 and len(decl) == len(set(decl)) == total
        assert Counter(probes) == Counter(decl)+Counter('cellScalar_ok_'+k for k in keys)
        print(suffix, total, 'distinct theorems,', len(probes), 'probe commands')
    print('self-test passed, 19 sources and 308 probes')


if __name__ == '__main__':
    if sys.argv[1:] == ['--self-test']:
        test()
    else:
        main(Path(sys.argv[1]))
