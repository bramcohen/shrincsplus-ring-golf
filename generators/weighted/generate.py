"""Generate and checksum all 1037 weighted Lean modules before installation."""
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def pack(x, i):
    assert 0 <= i < 128 and x >= 0
    shift = max(0, x.bit_length()-53)
    assert shift < 256 and x == ((x >> shift) << shift)
    return (x >> shift) + (shift << 53) + (i << 61)


def plans():
    data = (HERE/'rates.txt').read_text().splitlines()
    factors = [tuple(map(int, line.split())) for line in (HERE/'factors.txt').read_text().splitlines()]
    for j,k,n,u,h,z in factors:
        data.append(f'{16<<k} {n} {j} {u/4096} {h/4096} {z/4096}')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'dual'
        subprocess.run(['clang++','-std=c++17','-O3',HERE/'plan.cpp','-o',exe],check=True)
        out = iter(subprocess.check_output([exe],input='\n'.join(data)+'\n',text=True).splitlines())
    for row in factors:
        plan = []
        for t in reversed(range(row[0]+1)):
            line = next(out).split()
            assert line[0]=='T' and int(line[1])==t
            step,ratio,*cells=map(int,line[2:])
            bits = 0
            for s,v,i in zip(*[iter(cells)]*3):
                assert s < 42 and not ((bits>>(68*s))%(1<<68))
                bits += pack(v,i)<<(68*s)
            plan.append((step,ratio,bits))
        line = next(out).split()
        assert list(map(int,line[:3]))==list(row[:3])
        yield ceiling(row, list(reversed(plan)))


def unpack(bits, k):
    field = bits >> (68*2*k)
    mantissa = field % 2**53
    shift = (field>>53)%256
    return Q(mantissa << shift, 2**160)


def ceiling(row,plan):
    j,k,n,u,h,z = row
    w = 16<<k
    _,r,bits = plan[0]
    total = sum(comb(n,i)*(w-1)**(n-i)*unpack(bits,min(i,5))*Q(r,65536)**max(0,i-5)
                for i in range(n+1))/w**n
    return (j,k,n,u,h,z,ceil(total*2**256)),plan


def render(row,plan):
    j,k,n,u,h,z,cap = row
    key = f'R{j}K{k}N{n}'
    text = f"""import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.{key}

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨{16<<k},{n},{j}⟩
def factors := Factors.ofNum {u} {h} {z}
"""
    for t in reversed(range(j+1)):
        e,r,x = plan[t]
        d,v,prev = ('Table.last','(F.ofN 1)','(Suffix.last _ _)') if t==j else (
            f'g{t+1}',f'v{t+1}',f'h{t+1}')
        text += f"""
private def p{t} : Recipe := ⟨{e},{r},0x{x:x}⟩
private def g{t} := p{t}.grid factors row {t} {d}
private def v{t} := p{t}.nextRatio factors row {t}
private theorem ck{t} : p{t}.check factors row {t} {d} {v} = true := by decide +kernel
private theorem h{t} : Suffix factors row {t} g{t} v{t} :=
  Suffix.extend p{t} (by decide) {prev} ck{t}
"""
    return text+f"""
def ceiling : ℕ := {cap}

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.{key}
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
"""


def generate(dest):
    expected = {}
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split()
        expected[name] = digest
    if len(expected) != 1037:
        raise ValueError('Incomplete checksum list')
    files = {}
    for row, plan in plans():
        j,k,n,*_ = row
        name = f'Uniform2754LateWeightedR{j}K{k}N{n}.lean'
        source = render(row,plan).encode()
        if sha256(source).hexdigest() != expected.pop(name):
            raise ValueError(f'Checksum mismatch for {name}')
        files[name] = source
    if expected:
        raise ValueError('Missing rows')
    dest.mkdir(parents=True,exist_ok=True)
    for name,source in files.items():
        p = dest/name
        if p.exists() and p.read_bytes() != source:
            raise FileExistsError(f'Different file at {p}')
    for name,source in files.items():
        p = dest/name
        if not p.exists():
            p.write_bytes(source)
    print(f'Verified {len(files)} modules in {dest}')


if __name__ == '__main__':
    generate(Path(sys.argv[1]))
