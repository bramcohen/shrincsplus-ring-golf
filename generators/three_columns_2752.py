"""Verify old selector indices, then rebuild and hash both table families."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ref = 'bc980c847d69ea01abca4161043aa5f06c43f2bc'
for family, height, key in [('MinimalTable',7,'t'), ('AggData',3,'d')]:
    for z in range(7):
        p = Path(f'src/Uniform2752InteriorBandSieve{family}{z}.lean')
        s = subprocess.check_output(['git','show',f'{ref}:{p}'],text=True)
        left, proof = s.split('theorem tab_ok')
        prefix, definitions = left.split(f'def {key}00 :',1)
        values, arms = (f'def {key}00 :' + definitions).split('def tab : Nat → Nat → List (Nat × Nat)\n')
        expected, matches = [], []
        for r in range(height):
            for c in range(3):
                name = f'{key}{r}{c}'
                val = (f'computed.getD {3*r+c} []' if key == 't'
                       else f'(eval% aggregateRows {z} {r} {c})')
                expected.append(f'def {name} : List (Nat × Nat) := {val}')
                matches.append(f'  | {r}, {c} => {name}')
        assert values.strip() == '\n'.join(expected)
        assert arms.rstrip() == '\n'.join(matches+['  | _, _ => []'])
        prefix = re.sub(r'/-!.*?-\/\n\n', '', prefix, flags=re.S)
        select = 'select3'
        if key == 'd':
            prefix += f'private def computed : List (List (Nat × Nat)) := (eval% replayAggregate {z})\n'
            select = 'Uniform2752InteriorBandSieveMinimal.select3'
        data = (prefix + f'def tab := {select} {height} computed\n\ntheorem tab_ok' + proof).encode()
        print(sha256(data).hexdigest(), p, sep='  ')
        if sys.argv[1:] == ['--write']:
            p.write_bytes(data)
        else:
            assert p.read_bytes()==data
