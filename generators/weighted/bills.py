"""Emit one projected billing proof per weighted row, checking the row source first."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PREFIX = 'Uniform2754LateWeighted'


def proof(key, j,k,n,a,b,c,ceiling,charge,size,ticks):
    ratio = charge * Fraction(ceiling,ticks * 2**(256+20+11*n))
    common = f'{key}.ceiling {ticks} {ratio.numerator} {ratio.denominator} {a} {b} {c}'
    tail = f"""    (by decide +kernel) {key}.bound (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    if n>28:
        assert 3 <= size <= 11
        return f"""
theorem paid{size} : Billing.high {k} {n} {j} {size} {ticks} :=
  fun hn hj => Endpoint.fit {k} {n} {j} {size} {common}
    (cellWeight {k} {n-1} {j}) hn hj (by decide)
{tail}"""
    assert size == 0
    return f"""
theorem paid : Billing.late {j} {k} {n-1} {ticks} :=
  LateRow.fit {k} {j} {n} {min(11,45-j)} {common}
    (Late.scale {k} {n-1}) (by decide) (by decide)
{tail}"""


def modules(src):
    rows = {name:digest for digest,name in
            (s.split() for s in (HERE/'SHA256SUMS').read_text().splitlines())}
    charges = (HERE/'charges.txt').read_text().splitlines()
    factors = (HERE/'factors.txt').read_text().splitlines()
    for row,line in zip(factors,charges,strict=True):
        j,k,n,a,b,c = map(int,row.split())
        jj,kk,nn,num,den,*cells = line.split()
        assert [j,k,n]==list(map(int,[jj,kk,nn]))
        charge = Fraction(int(num),int(den))
        key = f'R{j}K{k}N{n}'
        path = src/(PREFIX+key+'.lean')
        source = path.read_bytes()
        if sha256(source).hexdigest() != rows.pop(path.name):
            raise ValueError(f'Row mismatch at {path}')
        ceiling = int(re.search(r'def ceiling : ℕ := (\d+)',source.decode())[1])
        header = f"""import Uniform2754LateWeightedBilling
import {PREFIX}{key}

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
namespace Fast.{key}

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
"""
        body = ''.join(proof(key,j,k,n,a,b,c,ceiling,charge,*map(int,v.split(','))) for v in cells)
        footer = f"""
end Fast.{key}
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
"""
        yield PREFIX+'Bill'+key+'.lean', (header+body+footer).encode()
    if rows:
        raise ValueError('Incomplete rows')


if __name__ == '__main__':
    src = Path(sys.argv[1])
    checks = {name:digest for digest,name in
              (s.split() for s in (HERE/'BILLS.sha256').read_text().splitlines())}
    result = dict(modules(src))
    if len(result)!=1037 or checks!={f:sha256(s).hexdigest() for f,s in result.items()}:
        raise ValueError('Bill checksums differ')
    for name,source in result.items():
        p = src/name
        if p.exists() and p.read_bytes()!=source:
            raise FileExistsError(f'Different file at {p}')
    for name,source in result.items():
        p = src/name
        if not p.exists():
            p.write_bytes(source)
    print(f'Verified {len(result)} billing modules in {src}')
