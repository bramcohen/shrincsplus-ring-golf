"""Replay source transformations and match published program digests without running their products."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

scripts = Path(__file__).resolve().parent
notes = scripts.parent

def script(name):
    return scripts / f'Reader{name}2752.py'

def transform(name, data, *args):
    return subprocess.check_output([sys.executable, '-I', '-B', str(script(name)), *args], input=data)

def verify(name, data, index=0):
    text = (notes / f'Reader{name}2752.md').read_text()
    digest = sha256(data).hexdigest()
    expected = re.findall(r'\b[0-9a-f]{64}\b', text)[index]
    assert digest == expected, (name, digest, expected)
    print(name, digest)

src = subprocess.check_output(['git', 'show', '1ae4bcd6d:docs/reduction/scripts/ProductBatch2752.py'])
for stage in ['Stride','Width','Combined','Empty','SplitInterval','Prefix','ShiftMerge','GuardContract']:
    src = transform(stage, src)
    if stage not in ('Stride','Width'):
        verify(stage, src)
    # Width and Combined assert the input hashes of Stride and Width respectively.
cuts = script('IntervalCuts').read_bytes()
for stage in ['Ten','Nineteen']:
    src = transform(stage, src, 'run')
    cuts = transform(stage, cuts, 'cuts')
    verify(stage, src)
    verify(stage, cuts, 2)
verify('Radix', transform('Radix', src))
for first, second in [('ParityDot','Reverse'),('RadBill','Endpoint')]:
    middle = transform(first, script('Selector').read_bytes())
    verify(first, middle)
    verify(second, transform(second, middle))
