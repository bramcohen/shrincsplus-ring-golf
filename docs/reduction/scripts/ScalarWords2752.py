"""Check a packed representation of the retained continuation rows and size the exact cut."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv
import re
import runpy
import subprocess
import sys

reader = runpy.run_path(str(Path(__file__).with_name('RadiusRebuild2752.py')))
pin = reader['pin']


def main(path):
    assert __debug__
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    stats = Counter()
    digest = sha256()
    rows = {}
    for row in csv.DictReader(raw.decode().splitlines(),delimiter='\t'):
        m = row['module']
        found = re.fullmatch(r'ProductScalar(\d+_\d+)Cuts2752(?:Table|B[048])?',m)
        if not found or found[1] in reader['pruned']:
            continue
        tag = found[1]
        q,u = map(int,tag.split('_'))
        data = subprocess.check_output(['git','show',pin+':src/'+m+'.lean'])
        assert len(data) == int(row['bytes'])
        text = data.decode()
        stats.update(files=1,total=len(data))
        if 'def valT_' in text:
            start = text.index('def valT_'+tag)
            tree = text[start:text.index('theorem seed_ok',start)].rstrip()
            vals = reader['evaluate'](tree,q)
            stats.update(trees=len(tree.encode()),cells=1)
            for b in range(12):
                seq = vals[b*(q+1):(b+1)*(q+1)]
                rows[q,u,b] = seq
                if u == 32 and b >= 5:
                    continue
                bits = max(1,max(seq).bit_length())
                word = sum(v << (i*bits) for i,v in enumerate(seq))
                assert [word >> (i*bits) & ((1<<bits)-1) for i in range(q+2)] == seq+[0]
                assert word.bit_length() <= 7000
                digest.update(f'{tag} {b} {bits} {word:x}\n'.encode())
                stats.update(rows=1,entries=len(seq),hex=len(hex(word)))
        for line in text.splitlines(True):
            if line.startswith('private theorem part'):
                assert line.endswith(':= by decide +kernel\n')
                stats.update(parts=1,checks=len(line.encode()))
            if line.startswith('#print axioms part'):
                stats.update(reports=1,prints=len(line.encode()))
    for q in range(12,26):
        for b in range(5,12):
            assert rows[q,16,b] == rows[q,32,b]
    assert stats['cells']==33 and stats['parts']==stats['reports']
    tables = stats['trees']-stats['hex']-60*stats['rows']-200*stats['cells']
    cuts = stats['checks']+stats['prints']-24*stats['parts']
    print(stats,digest.hexdigest())
    print(tables,cuts,tables+cuts-607000-145000)


if __name__ == '__main__':
    main(sys.argv[1])
