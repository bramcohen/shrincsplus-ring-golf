"""Join four preselected source groups. Run from the repository root with --write or --check."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import csv
import re
import subprocess
import sys

sys.path.insert(0, str(Path.cwd() / 'tools'))
from build import EXTERNAL_ROOTS, header_imports

assert __debug__
assert sys.argv[1:] in (['--write'], ['--check'], ['--plan'])
base = '694d149eae4f29ead38bd86b076c416da6baa681'
pc = 'Uniform2752FinalPProduct'
walk = 'Uniform2754ChainWarmProofFour'
members = {
    'Contract': [pc+'Cell11_16StepA'],
    'Guard': [pc+'Cell17_32Defs',pc+'Cell17_32StepG'],
    'Shape': [pc+'FullLowShape2'],
    'Walk': [walk+'RootRates',walk+'RearChecks'],
}
# Frozen WholeSerial inputs (peak bytes, resident units, donor CPU centiseconds).
observations = {
    'Contract': [(9752051712,5787,15295)],
    'Guard': [(7310344192,50353,4311),(8129658880,10365,48090)],
    'Shape': [(8727740416,4554,25817)],
    'Walk': [(8513912832,4399,2939),(8487665664,6243,4911)],
}
expected = {
    'Contract':'63ea0320111abd7ca07951b9929a999838be879a95dd8a9cfaa1b397f8482acc',
    'Guard':'963defe8937f5f7dc56e40b04d2dfa3af289c5b61a5112ce333be447fa94386e',
    'Shape':'51ed90fca20940e900782ff241e12e4d8c6d30a920ea9a8066de86f313263740',
    'Walk':'2a3b30b213122648635558feffd18af3fd6c7755c5b4d11b8e9ab68da942cb3f',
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


with open('tables/EXCLUDED.csv') as f:
    excluded = {row['module'] for row in csv.DictReader(f)}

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
        if m.startswith(walk):
            # Both originals rely on EOF to close these scopes.
            scopes = re.findall(r'(?m)^(?:namespace |noncomputable section|section|end).*$', body)
            assert scopes[1:]==['noncomputable section','namespace FourPool']
            assert scopes[0].startswith('namespace Short2755.')
            body = body.rstrip()+'\nend FourPool\nend\nend '+scopes[0].split()[1]+'\n'
        sections.append('section\n'+body.rstrip('\n')+'\nend\n')
        seen.add(m)
    # An indirect import of an original would redeclare its constants.
    pending = list(imports)
    external = set()
    while pending:
        d = pending.pop()
        if d in external or d.partition('.')[0] in EXTERNAL_ROOTS:
            continue
        assert d not in internal, d
        if d not in blobs:
            # The queue supplies these tables and checks their transitive imports.
            assert d in excluded, d
            external.add(d)
            continue
        external.add(d)
        pending.extend(header_imports(source(d)))
    print("excluded frontier",len(external-blobs.keys()))
    out = ''.join('import '+d+'\n' for d in imports)
    out += 'set_option profiler true\nset_option profiler.threshold 100\n' + ''.join(sections)
    assert header_imports(out)==list(imports)
    assert out.count('#print axioms')==sum(source(m).count('#print axioms') for m in group)
    return out.encode()


for tag,group in members.items():
    path = Path('src/WholeBatch'+tag+'.lean')
    payload = bundle(group)
    obs = observations[tag]
    assert len(obs)==len(group) and sha256(payload).hexdigest()==expected[tag]
    base_rss = 7 * 2**30
    screen = base_rss + sum(max(0,r-base_rss)+32*2**20+12288*n for r,n,_ in obs)
    assert screen < 10**10
    print('screen bytes',screen,'predicted body s',sum(t-940 for _,_,t in obs)/100)
    if sys.argv[1]=='--write':
        path.write_bytes(payload)
    elif sys.argv[1]=="--check":
        assert path.read_bytes()==payload
    print(tag,len(group),sum(len(source(m).encode()) for m in group),len(payload),
          payload.count(b'#print axioms'),sha256(payload).hexdigest())

cat.stdin.close()
assert cat.wait()==0
