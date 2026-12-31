"""Replay the S ledger together with the source branch for both retained suppliers."""
from functools import lru_cache
from pathlib import Path
import csv
import hashlib
import re
import subprocess
import sys

main = '339386afd172a8757d2d44c12a1465f0d8a734ff'
source = '275c88ebb605329223b4c80f3c66d8c7bc2da1bd'
p = 'Uniform2754ChainRadiusProofJoint'
shift = p+'Shift'
warm = 'Uniform2754ChainWarmProof'
core = ['SecurityBands2752', 'SecurityClose2752']
roots = core + ['SourceFinalCheck2752']


def index(ref):
    return {line.split()[3][4:-5]: line.split()[2] for line in
            subprocess.check_output(['git','ls-tree','-r',ref,'src/']).decode().splitlines()
            if line.endswith('.lean')}


def run(folder, reader, launches=None):
    def ledger(filename,digest):
        path = folder / filename
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        return list(csv.reader(path.read_text().splitlines(),delimiter='\t'))

    fixed = {m:d.split() for m,d in ledger('graph.tsv',
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')}
    times = ledger('rest8847.tsv',
        'e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce')
    cpu = {m:max(0,round(float(t)*100)-576) for m,_,_,t,*_ in times[1:] if t!='-'}
    size = {m:int(n) for m,_,n,*_ in times[1:]}
    objects = index(source) | index(main)
    raw = {}

    @lru_cache(None)
    def deps(m):
        if m in fixed:
            return fixed[m]
        if m not in objects:
            return []
        reader.stdin.write((objects[m]+'\n').encode())
        reader.stdin.flush()
        data = reader.stdout.read(int(reader.stdout.readline().split()[2]))
        assert reader.stdout.read(1)==b'\n'
        raw[m] = len(data)
        return re.findall(r'(?m)^import (\w+)', data.decode())

    def close(start, flags):
        work = list(start)
        found = set()
        while work:
            m = work.pop()
            if m in found:
                continue
            found.add(m)
            d = deps(m)
            if 'C' in flags:
                if m == 'Uniform2752LocalFourNatural':
                    d = [shift+'Deck','Uniform2754ChainBandsPosted'] + d[1:]
                if m == warm+'TraceTotal':
                    d = [warm+'FourPrice',warm+'TraceReduction']
            if 'O' in flags and m.startswith(p):
                edit = {'OwnerLift22':'Owner22 Upper Bulk','Bulk':'Sparse',
                        'Owner22':'HotPaid','HotPaid':'HotSpan','HotSpan':'Sparse',
                        'OwnerLedger':'OwnerUnmuted OwnerBookMenu','OwnerMerge22':'OwnerFamily'}
                if 'K' not in flags:
                    edit['LaneCore'] = 'Sparse'
                if m[len(p):] in edit:
                    d = [p+x for x in edit[m[len(p):]].split()]
                if m == p+'Monotone':
                    d = [x for x in d if x!=p+'Receipt22']
            if 'P' in flags and m in {shift+'ModeKernel',shift+'BroadKernel'}:
                d = [x for x in d if x!='Uniform2754ChainPrefixProofCell']
            if 'F' in flags and m == shift+'LightJoined':
                d = d[:2]+['Uniform2752WalkGuardGrid']
            work.extend(d)
        return found

    def report(label, names):
        digest = hashlib.sha256(''.join(x+'\n' for x in sorted(names)).encode()).hexdigest()
        group = names & fixed.keys()
        print(label,len(names),sum(size[m] for m in group),
              sum(cpu[m] for m in group & cpu.keys())/100,len(group-cpu.keys()),
              sum(raw.get(m,0) for m in names-group),len(names-group-raw.keys()),digest)
        if launches and group:
            with launches.open() as file:
                print('whole bundles',sum(set(x['members'].split())<=group
                      for x in csv.DictReader(file,delimiter='\t')))

    assert close(core,'') == fixed.keys()
    flags = ''
    for flag,label in zip('COPF',['CW3','OW','PX','WF']):
        old = close(roots,flags)
        flags += flag
        new = close(roots,flags)
        assert new <= old
        cut = old-new
        if flag=='C':
            cut &= fixed.keys()
        if flag=='O':
            cut = {m for m in cut if m.startswith(p)}
            fallback = {m for m in old-close(roots,'COK') if m.startswith(p)}
            report('OW fallback',fallback)
        report(label,cut)
    other = close(roots,flags)-fixed.keys()-{'Init','Mathlib','Lean','Std'}
    report('non-S',other)
    print('absent',sorted(other-raw.keys()))
    reader.stdin.close()


if __name__ == '__main__':
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        run(Path(sys.argv[1]),proc,Path(sys.argv[2]) if len(sys.argv)>2 else None)
