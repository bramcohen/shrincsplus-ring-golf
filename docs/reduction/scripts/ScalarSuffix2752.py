"""Compare scalar continuations by evaluating the nested guards at every admissible input."""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess

reader = runpy.run_path(str(Path(__file__).with_name('RadiusRebuild2752.py')))
pin = reader['pin']
evaluate = reader['evaluate']


def main():
    assert __debug__
    files = subprocess.check_output(['git','grep','-l','^def valT_[0-9]',pin,'--','src'],text=True)
    tables = {}
    for file in files.splitlines():
        tag = re.search(r'ProductScalar(\d+_\d+)Cuts2752',file)[1]
        q,u = map(int,tag.split('_'))
        if not 12 <= q <= 25 or u not in (16,32):
            continue
        raw = subprocess.check_output(['git','show',file],text=True)
        body = raw.split('def valT_'+tag,1)[1].split('theorem',1)[0]
        assert (q,u) not in tables
        tables[q,u] = body,evaluate(body,q)
    digest = sha256()
    amount = entries = digits = 0
    for q in range(12,26):
        _,a = tables[q,16]
        t,b = tables[q,32]
        assert a[5*(q+1):] == b[5*(q+1):]
        assert a[4*(q+1):5*(q+1)] != b[4*(q+1):5*(q+1)]
        start = t.index('    if natLeBool 6 b then\n')
        stop = t.index('    else\n      if natLeBool 3 b then',start)
        x = t.index('          if natLeBool 5 b then\n',stop)
        y = t.index('\n          else\n',x)+1
        # Keep b=4 in a branch at the same depth. No indentation saving assumed.
        y += len('          else\n')
        z = t.index('\n        else\n',y)+1
        low = ''.join(line[2:] for line in t[y:z].splitlines(keepends=True))
        changed = t[:start] + f"    if natLeBool 5 b then valT_{q}_16 b k'\n" + t[stop:x] + low + t[z:]
        removed = t[start:stop]+t[x:y]
        old = [int(h,16) for h in re.findall('0x[0-9a-f]+',removed)]
        assert old[::-1] == a[5*(q+1):]
        entries += len(old)
        digits += sum(len(hex(v)) for v in old)
        amount += len(t.encode())-len(changed.encode())-2*len(low.splitlines())
        digest.update(changed.encode())
    print(entries,digits,amount,digest.hexdigest())


if __name__ == '__main__':
    main()
