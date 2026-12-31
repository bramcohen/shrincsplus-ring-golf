"""Compare private port rows with main first-parent edits and the W20 scalar split."""
from collections import Counter, defaultdict
import csv
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

MAIN = "1c37db3f2295bb15074ce1b23556db22157264b1"
SCALAR = "d51e45837454d5d0b2b9a90693dc3c226fb98209"
ROOT = Path(__file__).resolve().parents[3]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT).decode().splitlines()


@cache
def history(base, tip):
    changes = defaultdict(list)
    assert base in git("rev-list", "--first-parent", tip)
    for line in git("log", "--first-parent", "--diff-merges=first-parent", "--no-renames",
                    "--format=@%H %ct", "--name-only", base+".."+tip, "--", "src"):
        if line.startswith("@"):
            sha, time = line[1:].split()
        elif line:
            changes[line].append((sha, int(time)))
    return changes


@cache
def fork(ref):
    base, = git("merge-base", ref, MAIN)
    stamp, = git("show", "-s", "--format=%ct", ref)
    return history(base, MAIN), int(stamp)


def main(folder, output):
    if not __debug__ or output.resolve().is_relative_to(ROOT):
        raise ValueError("enable assertions and use a private output directory")
    output.mkdir(exist_ok=False)
    scalar = history(MAIN, SCALAR)
    main = {line.split('\t')[1]:line.split()[2] for line in git("ls-tree","-r",MAIN,"src")}
    counts = Counter()
    rows = []
    for path in sorted(folder.glob("*.tsv")):
        print(path.name, sha256(path.read_bytes()).hexdigest())
        with path.open() as f:
            reader = csv.DictReader(f,delimiter='\t')
            if not rows:
                columns = reader.fieldnames
            assert reader.fieldnames == columns
            for i, row in enumerate(reader,2):
                assert re.fullmatch(r'\w+',row['target']) and None not in row
                target = 'src/'+row['target']+'.lean'
                ref = row['ref']
                actual = main.get(target,'-')
                hits = []
                for sha,_ in scalar[target]:
                    hits.append(('scalar',sha))
                if ref == 'recovered-src':
                    counts['undated'] += 1
                else:
                    assert re.fullmatch('[0-9a-f]{40}',ref)
                    edits, stamp = fork(ref)
                    for sha, time in edits[target]:
                        hits.append(('after-ref' if time > stamp else 'fork-only',sha))
                if actual != row['mainBlob']:
                    sha, = git('log','--first-parent','-1','--format=%H',MAIN,'--',target)
                    hits.append(('baseline-mismatch',sha))
                counts['rows'] += 1
                rows.append((path.name,i,row,hits,actual))
    window = history("21705341fcbf01836fe62b06ce98472055cd8780",MAIN)
    changed = {p for p,h in window.items() if h}
    targets = {'src/'+r['target']+'.lean' for _,_,r,_,_ in rows}
    print(len(targets),'targets',len(changed),'changed paths',len(targets & changed),'intersections')
    print('undated targets present',sum(ref['ref']=='recovered-src' and actual!='-'
                                        for _,_,ref,_,actual in rows))
    for label, subset in [('conflicts',{'scalar','after-ref','baseline-mismatch'}),('fork-only',{'fork-only'})]:
        out = output/(label+'.tsv')
        unique = set()
        with out.open('w') as f:
            writer = csv.writer(f,delimiter='\t',lineterminator='\n')
            writer.writerow(['file','line','reason','commit','actualMainBlob',*columns])
            for name,i,row,hits,actual in rows:
                for reason,sha in hits:
                    if reason in subset:
                        counts[name,reason] += 1
                        unique.add(row['target'])
                        writer.writerow([name,i,reason,sha,actual,*row.values()])
        print(label,len(unique),'targets',sha256(out.read_bytes()).hexdigest())
    print(counts)


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
