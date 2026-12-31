"""Compare generated scalar pages with the forty split witnesses."""
import re
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from generators import CandidateProduct as p, CandidateProductRows as rows
from generators.CandidateOrdinaryTables import PRODUCT


def radii(src, cell):
    text = (src / f'Uniform2752FinalPProductCell{cell}Defs.lean').read_text()
    if cell == '6_16':
        return {(int(b),int(k),int(m)):int(v,16) for b,k,m,v in re.findall(
            r'^  \| (\d+), (\d+), (\d+) => (0x[0-9a-f]+)$',text,re.M)}
    block = text.split('def rawRad'+cell+' ',1)[1].split('def radLeaf',1)[0]
    vals = {}
    for line in block.splitlines():
        if mat := re.fullmatch(r'  \| (\d+) =>',line):
            b = int(mat[1])
        if mat := re.fullmatch(r'      \| (\d+) =>',line):
            k = int(mat[1])
        if mat := re.fullmatch(r'          \| (\d+) => (0x[0-9a-f]+)',line):
            vals[b,k,int(mat[1])] = int(mat[2],16)
    return vals


def run(src, survivors):
    seed = (src/'Uniform2754ChainGuardSeeds.lean').read_text()
    fixed = {}
    for k in range(4):
        block = seed.split(f'def seed{k} ',1)[1].split('| _',1)[0]
        for n,val in re.findall(r'\| (\d+) => (\d+)', block):
            fixed[k,int(n)] = int(val)
    count = cost = hits = roots = 0
    for q,u in sorted(PRODUCT):
        cell = f'{q}_{u}'
        f = (src/f'ProductScalar{cell}Cuts2752.lean').read_text()
        if 'def valT_' not in f:
            f = (src/f'ProductScalar{cell}Cuts2752Table.lean').read_text()
        page = f.split('def valT_'+cell,1)[1].split('theorem',1)[0]
        vals,rad = p.scalar(q,u,survivors)
        assert all(vals[11][k] == fixed[k,q-k] for k in range(4)), cell
        expected = [x for j in reversed(range(12)) for x in reversed(vals[j])]
        got = [int(x,16) for x in re.findall(r'0x[0-9a-f]+',page)]
        assert got == expected, (cell,len(got),len(expected))
        supplied = radii(src,cell)
        for b in range(11):
            for k in range(min(8,q)+1):
                for m in range(q-k+1):
                    assert supplied.get((b,k,m),0) == rad.get((b,k,m),0), (cell,b,k,m)
                    hits += 1
        if q >= 9:
            s = (src/f'Uniform2752FinalPProductCell{cell}Defs.lean').read_text()
            part = s.split('def scalar0_'+cell+' ',1)[1].split('| _',1)[0]
            high = {int(k):int(v,16) for k,v in re.findall(r'\| (\d+) => (0x[0-9a-f]+)',part)}
            assert all(high[k] == vals[0][k] for k in range(9,q+1))
            roots += q-8
        count += len(expected)
        cost += len(('def valT_'+cell+page).split('set_option')[0].rstrip().encode())
    print('cells',len(PRODUCT),'page entries',count,'page spans',cost,'radii',hits,'high roots',roots)


if __name__ == '__main__':
    run(Path(sys.argv[1]),rows.generate()[0])
