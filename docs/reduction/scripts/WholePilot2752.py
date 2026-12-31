"""Join three preselected source groups. Run from the repository root with --write or --check."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path.cwd() / 'tools'))
from build import EXTERNAL_ROOTS, header_imports

assert __debug__
assert sys.argv[1:] in (['--write'], ['--check'])
base = 'aa18b507155880fe6bc4701ca1c85506f69064f2'
# Ordered module names from WholeShards2752, WB360.
members = {
    'B003': '''
        Entry Alias29Eval4207 Alias29Eval5006 Alias29Eval5202 Alias29Eval5206 Alias29Eval5207
        Alias29Eval1000 Alias29Eval1001 Alias29Eval1201 Alias29Eval1202 Alias29Eval2000
        Alias29Eval2001 Alias29Eval2201 Alias29Eval2202 Alias29Eval3000 Alias29Eval3001
        Alias29Corners
    '''.split(),
    'B009': '''
        Alias29MEval3105 Alias29MEval3106 Alias29MEval3200 Alias29MEval3201 Alias29MEval3202
        Alias29MEval3203 Alias29MEval3204 Alias29MEval3205 Alias29MEval3206 Alias29MEval3300
        Alias29MEval3301 Alias29MEval3302 Alias29MEval3303 Alias29MEval3304 Alias29MEval3305
        Alias29MEval3306 Alias29MEval4100 Alias29MEval4101 Alias29MEval4102 Alias29MEval4103
        Alias29MEval4104 Alias29MEval4105 Alias29MEval4106 Alias29MEval4200 Alias29MEval4201
        Alias29MEval4202 Alias29MEval4203 Alias29MEval4204 Alias29MEval4205 Alias29MEval4206
        Alias29MEval4300 Alias29MEval4301 Alias29MEval4302 Alias29MEval4303 Alias29MEval4304
        Alias29MEval4305 Alias29MEval4306 Alias29MEval4400 Alias29MEval4401 Alias29MEval4402
        Alias29MEval5100 Alias29MEval5101 Alias29MEval5102 Alias29MEval5103 Alias29MEval5104
        Alias29MEval5105 Alias29MEval5106 Alias29MEval5200 Alias29MEval5201 Alias29MEval5202
        Alias29MEval5203 Alias29MEval5204 Alias29MEval5205 Alias29MEval5206 Alias29MEval5300
        Alias29MEval5301 Alias29MEval5302 Alias29MEval5303 Alias29MEval5304 Alias29MEval5305
        Alias29MEval5306 Alias29MEval5400 Alias29MEval5401 Alias29MEval5402 Alias29Dep
        Alias29HeaderWeights Alias29HeaderTracks Alias29HeaderLow Alias29HeaderRuns
        Alias29HeaderLate Alias29ContactsReplay Alias29HeaderPay
    '''.split(),
    'B032': '''
        Alias29ContactsFill Alias29ContactsOrient Alias29ContactsDiscount Alias29HeaderSuffix
        Alias29HeaderJoin Alias29ContactsPairSite MomentKeyTail Alias29ContactsDemand
        Alias29ContactsPairRun MomentKeyMass Alias29ContactsPairExit WeakTilt
        Alias29ContactsPairTariff WeakMask Alias29ContactsPairChoice WeakMean
        Alias29ContactsPairSegment WeakRate Alias29ContactsPairSparse
        Alias29ContactsPairTransfer Alias29ContactsPairStatus Alias29ContactsPairAdvance
        Alias29ContactsPairTail Alias29ContactsPairFill Alias29PinPrice Alias29PinChain
        Alias29PinAllProduct Alias29PinAllMoment Alias29PinAllSubset Alias29PinAllCore
        Uniform2754TransportConditional Alias29ContactsPairRankLite Alias29Wire
        Uniform2754TransportQueueSiteTrace Uniform2754TransportSubstitution
        Alias29ContactsPairGather Alias29HotSpec Uniform2754TransportChains
        Alias29ContactsPairGatherCell Uniform2754TransportQueueSiteTrial
    '''.split(),
}

blobs = {name[4:-5].replace('/', '.'):meta.split()[2]
         for line in subprocess.check_output(['git','ls-tree','-r',base,'src/'],text=True).splitlines()
         for meta,name in [line.split('\t',1)] if name.endswith('.lean')}
cat = subprocess.Popen(['git','cat-file','--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)


@cache
def source(name):
    cat.stdin.write((blobs[name]+'\n').encode())
    cat.stdin.flush()
    data = cat.stdout.read(int(cat.stdout.readline().split()[2]))
    assert cat.stdout.read(1)==b'\n'
    return data.decode()


def bundle(group):
    internal = set(group)
    assert len(group)==len(internal)
    seen = set()
    imports = {}
    sections = []
    for m in group:
        text = source(m)
        pattern = r'(?m)^import ([^\s]+)[ \t]*\n'
        names = re.findall(pattern,text)
        assert names==header_imports(text)
        for d in names:
            if d in internal:
                assert d in seen
            else:
                imports[d] = None
        body = re.sub(pattern,'',text)
        sections.append('section\n'+body.rstrip('\n')+'\nend\n')
        seen.add(m)
    # An indirect import of an original would redeclare its constants.
    pending = list(imports)
    external = set()
    while pending:
        d = pending.pop()
        if d in external or d.partition('.')[0] in EXTERNAL_ROOTS:
            continue
        assert d not in internal and d in blobs, d
        external.add(d)
        pending.extend(header_imports(source(d)))
    out = ''.join('import '+d+'\n' for d in imports)
    out += 'set_option profiler true\nset_option profiler.threshold 100\n' + ''.join(sections)
    assert header_imports(out)==list(imports)
    assert out.count('#print axioms')==sum(source(m).count('#print axioms') for m in group)
    return out.encode()


for tag,group in members.items():
    path = Path('src/WholePilot'+tag+'.lean')
    payload = bundle(group)
    if sys.argv[1]=='--write':
        path.write_bytes(payload)
    else:
        assert path.read_bytes()==payload
    print(tag,len(group),sum(len(source(m).encode()) for m in group),len(payload),
          payload.count(b'#print axioms'),sha256(payload).hexdigest())

cat.stdin.close()
assert cat.wait()==0
