"""Rebuild all sorted sparse bin modules. Use --write to install."""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import sys

root = Path(__file__).resolve().parents[1]
tools = runpy.run_path(str(root / 'docs/reduction/scripts/BinDifferences2752.py'))
for i in range(34):
    name = 'BinsData' + str(i)
    path = 'src/Uniform2752InteriorBandSieve' + name + '.lean'
    source = tools['original'](name)
    header, rest = source.split('noncomputable def rows : Rows := ')
    _, checks = rest.split('theorem', 1)
    header = header[:header.index('/-!')] + header[header.index('namespace Uniform'):]
    output = header.replace('import Uniform2752InteriorBandSieveBinsTab', 'import BinDifferences2752')
    output += 'set_option maxHeartbeats 120000000\n'
    output += f'noncomputable def rows : Rows := (eval% sortedRows {i})\n\n'
    _, rest = checks.split('theorem rows_good')
    claim, _ = rest.split(' := by', 1)
    output += 'theorem rows_good' + claim + ' := by\n  apply goodNine <;> decide +kernel\n\n'
    output += 'end Uniform' + rest.split('end Uniform')[1]
    names = re.findall(r'^theorem (\w+)', output, re.M)
    assert names == ['rows_good']
    output = output.replace('\nend Uniform', '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
                            + '\nend Uniform').encode()
    print(sha256(output).hexdigest(), '  ', path, sep='')
    if sys.argv[1:] == ['--write']:
        (root / path).write_bytes(output)
    else:
        assert output == (root / path).read_bytes()
