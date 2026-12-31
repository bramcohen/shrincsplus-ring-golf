"""Rebuild the five largest sparse bin modules. Use --write to install."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re
import runpy
import sys

root = Path(__file__).resolve().parents[1]
tools = runpy.run_path(str(root / 'docs/reduction/scripts/BinDifferences2752.py'))
for i in (4, 5, 3, 6, 2):
    name = 'BinsData' + str(i)
    path = 'src/Uniform2752InteriorBandSieve' + name + '.lean'
    source = tools['original'](name)
    header, rest = source.split('noncomputable def rows : Rows := ')
    literal, checks = rest.split('theorem', 1)
    data = tools['positions'](literal_eval(literal.strip()))
    encoded = tools['codec']['encode'](data)
    assert tools['codec']['decode'](encoded) == data
    output = header.replace('import Uniform2752InteriorBandSieveBinsTab', 'import BinDifferences2752')
    output += 'set_option maxHeartbeats 120000000\n'
    output += f'noncomputable def rows : Rows := (eval% replayRows {i} {len(data)} "{encoded}")\n\n'
    output += 'theorem' + checks
    names = re.findall(r'^theorem (\w+)', output, re.M)
    assert len(names) == 10
    output = output.replace('\nend Uniform', '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
                            + '\nend Uniform').encode()
    print(sha256(output).hexdigest(), '  ', path, sep='')
    if sys.argv[1:] == ['--write']:
        (root / path).write_bytes(output)
    else:
        assert output == (root / path).read_bytes()
