"""Write the shared directory and one file of packed frames per load."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_pair_page as pg
from late_direct_blocks import blocks, stream
from late_direct_codec import compact
from late_direct_full_bills import order, encode
from late_direct_rounded_pool import evaluate, replay
from late_direct_root import check
from late_direct_six_fees import source


def arr(data):
    return '(fun j => '+stream(data).replace('\n',' ') +')' if len(data)>1 else '(fun _ => '+hex(data[0] if data else 0)+')'
ns='Uniform2754.LateProduct.Fast.Bank.Run'
def directory(idx,mapping):
    h=','.join([*map(str,idx[:4]),*map(arr,idx[4:])])
    return f'''import LateDirectPartition
import LateDirectTables
import LateDirectLevelData

namespace {ns}.Shared

def key : Directory := ⟨{h}⟩

def indexMap : Map := ⟨{arr(mapping[0])},{arr(mapping[1])}⟩

def rates : Prices := ⟨detailTable,poolTable⟩

end {ns}.Shared
'''
def cell(n,content,idx,mapping):
    cells,pages,bills,tables=content
    lines=['import LateDirectDirectory','',f'namespace {ns}.Shared.N{n}', '']
    sizes={}
    for u,b,kind in sorted(pages[n]):
        if b==0 or kind: continue
        h,t,l=pg.encode(idx,n,b,pages[n][u,b,0])
        pool=pages[n][u,b,1]
        assert all(0<x<2**19 for x in pool.values())
        assert all(k<=n for i,k in pool)
        v=blocks([pool.get((i,k),0)for k in range(n+1)for i in (0,1)],19)
        name='x'+str(u)if b==1 else 'f'+str(b)
        sizes[u,b]=l
        lines.append(f'def {name} : Frame := ⟨{hex(h)},{arr(t)},{arr(v)}⟩')
    for b in range(8,11):
        count,f,p=encode(idx,mapping,bills,n,b)
        lines+=['',f'def a{b} : Charges := ⟨{count},{arr(f)},{arr(p)}⟩',
            f'def u{b} (j : Nat) := '+stream([tables[n,4*b+c]for c in range(4)]).replace('\n',' '),
            f'def q{b} := Span.rounded Span.terminalLevels {n} {b} u{b}']
    lines+=['','def row (u : Nat) : Nat → Frame',
        '  | 1 => if u=16 then x16 else if u=32 then x32 else x64']
    lines+=[f'  | {b} => f{b}' for b in range(2,11)]
    lines+=['  | _ => f10','','def prices : Nat → Charges','  | 8 => a8','  | 9 => a9','  | _ => a10','',
        'def tape (u : Nat) : Tape :=',
        f'  ⟨2^4096,key,row u,fun b => (prices b).book key indexMap b {n}⟩','',
        f'end {ns}.Shared.N{n}','']
    return compact('\n'.join(lines)),sizes
def generate(path, content):
    idx=pg.directory(content[1])
    mapping=order(idx,content[2])
    (path/'LateDirectDirectory.lean').write_text(directory(idx,mapping))
    sizes={}
    for n in range(7,29):
        text,sizes[n]=cell(n,content,idx,mapping)
        (path/f'LateDirectFrames{n}.lean').write_text(text)
    return sizes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    path = Path(__file__).resolve().parents[3]/"src"
    deck = replay.R.generate(verify=True)
    content = evaluate(deck)
    check(deck, content[0], content[1])
    assert (path/"LateDirectSixFees.lean").read_text() == source(content[0])
    generate(path, content)
