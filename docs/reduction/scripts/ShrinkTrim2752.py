"""Produce direct chain certificates from the original trim jobs."""
from pathlib import Path
import csv
import re
import sys
from hashlib import sha256

root, inventory, dest = map(Path,sys.argv[1:4])
dest.mkdir()
prefix = 'Uniform2754RimArithmeticFusion'
fusion = 'Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion'
manifest = []
total = old = pairs = trees = 0
pat = re.compile(prefix+r'((?:Late|Early)34)(Trim(Block|Tree)(\d+)At(\d+)N(\d+))')
with inventory.open() as fp:
    files = {r['module']:int(r['bytes']) for r in csv.DictReader(fp,delimiter='\t')
             if r['kind']=='excluded' and pat.fullmatch(r['module'])}

for name,size in sorted(files.items()):
    side,part,kind,bank,offset,count = pat.fullmatch(name).groups()
    body = (root/(name+'.lean')).read_text()
    assert len(body.encode())==size
    old += size
    ns = f'{fusion}.Closed{side}.{part}'
    a,need = re.search(r'^theorem certified : Chain n w (\d+) (?:Depot\.)?table (.+) support answer :=',body,re.M).groups()
    chain = f'Chain n w {a} Depot.table {need}'
    support = re.search(r'^def support := (.+)',body,re.M)[1]
    im = ['ShrinkTrim2752','Uniform2754RimArithmeticScaleAdaptiveRadius']
    seg = ''
    if kind == 'Block':
        im.extend(['Uniform2754RimArithmeticScaleAdaptiveSupport'+bank,prefix+'Depot'+side+'Closed2752'])
        parts = re.findall(r'^namespace (P\d+)\n(.*?)^end \1$',body,re.M|re.S)
        assert len(parts)*2 == int(count)
        children = []
        contents = f'open Adaptive.Support{bank}\n'
        for label,p in parts:
            children.append(label)
            pairs += 1
            contents += f'\nnamespace {label}\n'
            right = re.search(r'def batch : Adaptive.Support := \[\(p0,right(\d+)\),\(p1,right(\d+)\)\]',p).groups()
            terms = []
            for i in (0,1):
                idx = re.search(rf'def p{i} : Pattern := Pool.frontPattern (\d+)',p)[1]
                s = re.search(rf'theorem quiet{i} : Adaptive.quiet (\d+) ',p)[1]
                contents += f'def z{i} : Job := (Pool.frontPattern {idx},right{right[i]})\n'
                args = f'n w {a} Depot.table z{i} {s}'
                contents += f'theorem pass{i} : Direct.pass {args} = true := by decide +kernel\n'
                terms.append(f'Direct.single {args} c h')
            contents += f'''def batch : Adaptive.Support := [z0,z1]
def answer (c h : Nat) := {terms[0]} + {terms[1]}
theorem link : {chain} batch answer :=
  Direct.pair pass0 pass1
#print axioms pass0
#print axioms pass1
#print axioms link
end {label}
'''
        decl,proof = 'batch','link'
    else:
        trees += 1
        children = [x.removesuffix('.support') for x in support.split(' ++ ')]
        pos = int(offset)
        for child in children:
            m = pat.fullmatch(prefix+side+child)
            assert prefix+side+child in files and m[4]==bank and int(m[5])==pos
            pos += int(m[6])
            im.append(prefix+side+child+'Closed2752')
        assert pos == int(offset)+int(count)
        contents = ''
        decl,proof = 'support','certified'
        seg = f'''
theorem segment : {chain}
    ((Adaptive.Support{bank}.routes.drop {offset}).take {count}) answer := by
  have e : (Adaptive.Support{bank}.routes.drop {offset}).take {count} = support := rfl
  rw [e]
  exact certified
#print axioms segment
'''
    assert support==' ++ '.join(ch+'.'+decl for ch in children)
    expr = children[0]+'.'+proof
    for child in children[1:]:
        expr = f'Direct.append ({expr}) {child}.{proof}'
    answers = ' + '.join(x+'.answer c h' for x in children)
    text = '\n'.join('import '+m for m in im)+f'''

/-! ShrinkTrim2752.py, direct chain certificates. -/
namespace {ns}
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
{contents}
def support := {support}
def answer (c h : Nat) := {answers}
theorem certified : {chain} support answer :=
  {expr}
#print axioms certified
{seg}end {ns}
'''
    data = text.encode()
    out = name+'Closed2752.lean'
    with (dest/out).open('xb') as f:
        f.write(data)
    total += len(data)
    manifest.append(f'{sha256(data).hexdigest()}  {out}\n')
assert (len(files),trees,pairs)==(516,61,1357)
digest=''.join(manifest).encode()
(dest/'SHA256SUMS').write_bytes(digest)
print(len(files),'modules',trees,'trees',pairs,'pairs',old,'old',total,'new',old-total,'saved')
print(sha256(digest).hexdigest(),' SHA256SUMS')
