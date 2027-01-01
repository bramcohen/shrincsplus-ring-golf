"""Compare named declaration bodies in the S projection, excluding headers."""
import csv
import re
import sys
from pathlib import Path
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderLoadCut2752 import source


def clean(body):
    body = re.sub(r'/-.*?-/', '', body, flags=re.S)
    return '\n'.join(line.split('--')[0].rstrip() for line in body.splitlines()
                     if line.split('--')[0].strip())


def declarations(body):
    return dict(re.findall(r'^(?:theorem|def) (\w+)\b([^\n]*(?:\n[ \t][^\n]*)*)',
                           clean(body), re.M))


def main(path):
    assert sha256(Path(path).read_bytes()).hexdigest() == (
        '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')
    with open(path) as f:
        sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(f, delimiter='\t')
                 if r['origin'] == 'src'}
    bodies = dict(source(sizes))
    prefix = 'Uniform2752FinalPProduct'
    names = set()
    total = 0
    shared = {'rootSet_piFinset_eq_coreSetFiber', 'statusToMix_zero_eq_rsRoot'}
    files = set()
    retained = {}
    core = 0
    for suffix in ('StepsR6', 'StepsR7', 'StepsR8', 'RootCostV1',
                   'RootCostV2', 'RootCostV3', 'RootCostV4'):
        m = prefix + suffix
        files.add(m)
        original = declarations(bodies[m])
        narrow = declarations(bodies[m + 'N'])
        assert narrow.keys() <= original.keys()
        assert not names.intersection(narrow)
        names.update(narrow)
        size = sum(len(original[k].encode()) for k in narrow)
        total += size
        if not suffix.startswith('RootCostV') or suffix == 'RootCostV1':
            core += size
        retained[m] = '\n'.join(v for k, v in original.items() if k not in narrow)
        print(suffix, len(narrow), size, len(original) - len(narrow))
    print('Total', len(names), total, 'core', core)
    watch = re.compile(r'\b(?:' + '|'.join(sorted(names | shared)) + r')\b')
    assert not any(watch.search(v) for v in retained.values())
    qualified = re.compile(r'\bStepsR\.(?:' + '|'.join(sorted(names)) + r')\b')
    for m, body in bodies.items():
        seen = set(watch.findall(clean(body)))
        if seen and m not in files:
            assert m.endswith('N') and (m[:-1] in files or m == prefix + 'RootCostV5N'), m
            assert not qualified.search(clean(body)), m
            print(m, len(seen))


if __name__ == '__main__':
    main(sys.argv[1])
