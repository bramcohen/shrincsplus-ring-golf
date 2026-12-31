"""Count the partial replacement and joint replacement cuts in unmerged objects."""
from fractions import Fraction
from pathlib import Path
import runpy
import subprocess

base='027fe2d8420f1a2b85bbc220dced730450510188'
low='32f1ea6836e132c106d3460569b5088ed3b851b9'
high='1c81248bee943bcbcf7b0daf6a98f16b06878e1d'
imports=runpy.run_path('tools/build.py')['header_imports']
outside=set('''Alias29ContactsPairTapeCompose Alias29ContactsPairTapeShared Alias29FieldOps
Alias29PairedShareEq Uniform2754Ledger Uniform2754PairedHighFirst Uniform2754PairedLowRows
Uniform2754PairedLowSparse Uniform2754PairedLowSparseEq Uniform2754PairedLowWidth
Mathlib.Tactic.Eval Uniform2754PairedHighBatch Uniform2754PairedHighComplete
Uniform2754PairedHighMediumComplete Uniform2754PairedHighShared Uniform2754PairedHighSlices'''.split())
callers={'Uniform2754'+n for n in ('Limited','PairedLowComplete','RaisedLedger','Remaining',
                                 'RetainedLedger','TightLedger')}
schedule='Uniform2754PairedHighDuoSchedulePacked2752'


def changes(ref):
    return {Path(s).stem for s in subprocess.check_output(
            ['git','diff','--name-only',base,ref,'--','src'],text=True).splitlines()}


L,H=changes(low),changes(high)
assert not L&H
assert {n for n in L if not n.startswith('ExactMask')}==callers
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    cache={}
    def read(ref,n):
        if (ref,n) not in cache:
            proc.stdin.write(f'{ref}:src/{n}.lean\n'.encode())
            proc.stdin.flush()
            fields=proc.stdout.readline().split()
            assert len(fields)==3 and fields[1]==b'blob',(ref,n)
            b=proc.stdout.read(int(fields[2]))
            assert proc.stdout.read(1)==b'\n'
            cache[ref,n]=(len(b),set(imports(b.decode())))
        return cache[ref,n]

    def walk(roots,lo,hi):
        todo=list(roots)
        result={}
        while todo:
            n=todo.pop()
            if n in result or n in outside:
                continue
            ref=low if lo and n in L else high if hi and n in H else base
            size,edges=read(ref,n)
            result[n]=size
            todo.extend(edges)
        return result

    before=set()
    after=set()
    net=0
    edges=0
    for n in callers:
        a,old=read(base,n)
        b,new=read(low,n)
        assert all(x.startswith('Uniform2754PairedLowWidthRun') for x in old-new)
        assert all(x.startswith('ExactMask') for x in new-old)
        assert len(old-new)==len(new-old)
        before.update(old-new)
        after.update(new-old)
        net+=b-a
        edges+=len(old-new)
    assert edges==38 and len(before)==len(after)==22
    for n in ('Uniform2752HeavyBillParts','Uniform2754Remaining'):
        assert schedule in read(base,n)[1] and schedule in read(low,n)[1]
    old_l=walk(before,False,False)
    old_h=walk([schedule],False,False)
    assert not old_l.keys()&old_h.keys()
    assert (len(old_l),sum(old_l.values()))==(426,1569717)
    assert (len(old_h),sum(old_h.values()))==(321,331112)
    print('caller bytes',net)
    for lo,hi in [(False,False),(True,False),(False,True),(True,True)]:
        a=walk(after if lo else before,lo,hi)
        b=walk([schedule],lo,hi)
        common=set(a)&set(b)
        nonshared=set(a)-set(b)
        total=sum((a|b).values())+(net if lo else 0)
        cost=round(total*Fraction(341*4411,467*4670))
        print(int(lo),int(hi),len(nonshared),sum(a[x] for x in nonshared),
              len(common),sum(a[x] for x in common),len(b),sum(b.values()),
              total,cost,35110484+cost,1556052+cost)
        if lo:
            assert not any('WidthRun' in n or 'PairedLowProfile' in n for n in a)
            assert L-callers <= a.keys()
        if hi:
            assert H<=b.keys()
            assert not any('PairedHighBundle' in n for n in b)
    proc.stdin.close()
    assert proc.wait()==0
