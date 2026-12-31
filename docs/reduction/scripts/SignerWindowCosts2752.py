"""Check a packed-code access scenario against signer windows and matched queue logs."""
from decimal import Decimal
from pathlib import Path
import re
import runpy
import subprocess
import sys

shared = runpy.run_path(str(Path(__file__).with_name('SignerSharedBlocks2752.py')))
root = shared['ROOT']
job = Path(sys.argv[1]) / 'P-20261230T150400-primary-a5lower2'
user = Decimal(0)
system = Decimal(0)
total = [0, 0, 0, 0]


def check(words, index, n):
    q = min(index // 64, len(words) // 64)
    short = words[64*q:][index-64*q:][:n]
    assert short == words[index:index+n] and len(short) == n
    total[0] += 1
    total[1] += index
    total[2] += q
    total[3] += index - 64*q


for name in ('SignOfferZeroCode', 'SignOfferUpperCode', 'SignLogRun2752'):
    def blob(pin):
        return subprocess.check_output(['git', 'show', f'{pin}:src/{name}.lean'], cwd=root)
    source = blob('2d983209f')
    assert source == blob('7861ba0a8') == blob(shared['PIN']) == (job / (name + '.lean')).read_bytes()
    log = (job / (name + '.log')).read_text()
    assert (job / (name + '.olean')).stat().st_size and 'error:' not in log and 'sorryAx' not in log
    u, s = re.findall(r'([0-9.]+) user\s+([0-9.]+) sys', log)[-1]
    user += Decimal(u)
    system += Decimal(s)
    if name.startswith('SignOffer'):
        calls = re.findall(r'^shrincs_block .*?symRun \{\} \(region (0x[0-9a-f]+) (\d+)\)',
                           source.decode(), flags=re.M)
        assert len(calls) == source.count(b'shrincs_block ')
        for pc, n in calls:
            offset = int(pc, 16) - 4096
            assert offset >= 0 and offset % 4 == 0
            check(shared['a'], offset // 4, int(n))
    else:
        assert b'(image.code.drop 7964).take 42' in source
        check(shared['b'], 7964, 42)
    print(name, u, s)
print('windows, dropped words, skipped blocks, remaining dropped words', *total)
print('user', user, 'system', system, 'CPU', user+system)
for share in ('0', '0.05', '0.10', '0.20'):
    print('attributed share', share, 'net CPU seconds saved', user * Decimal(share) * Decimal('0.75') - 6)
