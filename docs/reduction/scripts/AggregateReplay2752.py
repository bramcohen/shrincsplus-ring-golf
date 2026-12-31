"""Check all 63 aggregate tables from the reconstructed sparse roots."""
from ast import literal_eval
from pathlib import Path
import re
import runpy
import subprocess

model = runpy.run_path(str(Path(__file__).with_name('MinimalReplay2752.py')))
count = 0
max_coeff = 0
for z in range(7):
    path = f'src/Uniform2752InteriorBandSieveAggData{z}.lean'
    text = subprocess.check_output(['git', 'show', model['base'] + ':' + path],
                                   cwd=model['root']).decode()
    old = re.findall(r'^def d(\d)(\d) .* := (.*)', text, re.M)
    assert len(old) == 9
    dense = model['roots'](z)
    for e, h, literal in old:
        total = 0
        for a in range(7):
            v = dense[a][int(e)]
            assert all(i < 4386 and x < 2**34 for i, x in model['sparse'](v))
            if (a == 0) + (z == 0) == int(h):
                total += max(13, 2**(a+1)-1) * max(7, 2**z-1) * v
        rows = list(model['sparse'](total))
        assert rows == literal_eval(literal)
        assert sum(c << (72*i) for i, c in rows) == total
        assert all(i < 4386 and c < 2**50 for i, c in rows)
        max_coeff = max([max_coeff] + [c for i, c in rows])
        count += len(rows)
print(count, max_coeff)
