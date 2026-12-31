"""Emit positive-m proof replacements in a new, optional output folder."""
from pathlib import Path
from hashlib import sha256
import re
import sys

import subprocess
from tempfile import TemporaryDirectory
source='cee444f0abf4f09f2509f38dac20fcf8d441ef0a'
root=Path(__file__).resolve().parents[1]
tmp=TemporaryDirectory()
base=Path(tmp.name)
def git(*args):
    return subprocess.check_output(['git',*args],cwd=root)
inputs=sha256()
for path in sorted(git('ls-tree','-r','--name-only',source,'src').decode().splitlines()):
    if not re.fullmatch(r'src/Uniform2752FinalPProductRankCertK_[01245]_[0-4](?:_F[0-9]+)?[.]lean',path):
        continue
    if '_0_F' in path:
        continue
    name=Path(path).name
    data=git('show',source+':'+path)
    inputs.update(name.encode()+b'\0'+data+b'\0')
    (base/name).write_bytes(data)
assert inputs.hexdigest()=='10cb8b025f6d056c2c0ffd1b414479117af22f8179b2e6a8a380a03245e00335'

prefix='Uniform2752FinalPProductRankCertK_'
pattern=re.compile(r"""theorem (foldK_\w+) :
    (CK_\w+).foldl (\(stepK .*?\)) \(\((.*?)\)\) =
    (encS \d+ \d+) \((SK_\w+).getD (\d+) default\) := by
  rw \[foldl_stepK_eq_groups, withGroups_pos (\d+) (\d+) \(by decide\), (cgK_\w+)\]
  decide \+kernel
#print axioms \1""")
out={}
size=pieces=delta=0
for sh in (1,2,4,5):
    for m in range(1,5):
        tag=f'{sh}_{m}'
        stem=prefix+tag
        chain=[]
        names=[]
        last=None
        for idx,f in enumerate(sorted(base.glob(stem+'_F*.lean'))):
            assert f.stem==stem+f'_F{idx}'
            src=f.read_text()
            rows=pattern.findall(src)
            n=len(rows)
            assert n and n==src.count('theorem ')==src.count('  decide +kernel'),f
            _,_,step,first,enc,bank,at,*_=rows[0]
            cs=[]
            groups=[]
            for i,(name,corner,fn,start,e,b,j,a,z,g) in enumerate(rows):
                assert (fn,e,b,int(j),int(a),int(z))==(step,enc,bank,int(at)+i,sh,m)
                assert name==f'foldK_{tag}_{len(chain)}' and g=='cgK'+corner[2:]
                assert last is None or last==start
                chain.append(name)
                cs.append(corner)
                groups.append(g)
                last=f'{enc} ({bank}.getD {j} default)'
            nm=f'blockK_{tag}_{idx}'
            names.append(nm)
            proof='Run.cons ?_ ('*n+'Run.empty _'+')'*n
            imports='\n'.join(re.findall(r'^import .*',src,re.M))
            out[f.name]=f'''{imports}
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem {nm} :
    [{", ".join(cs)}].flatten.foldl
      {step}
      ({first}) = {last} := by
  refine Run.out (fun i => {enc} ({bank}.getD ({at}+i) default)) {n-1} ?_
  refine {proof}
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos {sh} {m} (by decide)]
    simp only [{", ".join(groups)}]
    decide +kernel

#print axioms {nm}
end Uniform2754.ChainDetailed.Product.RankCert
'''
            size+=len(src.encode())
            pieces+=n
        f=base/(stem+'.lean')
        src=f.read_text()
        old='  rw ['+', '.join(chain)+']'
        assert src.count(old)==1
        hs=[f'e{i}' for i in range(len(names))]
        new='\n'.join(f'  have {h} := {name}' for h,name in zip(hs,names))
        new+='\n  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append] at '+' '.join(hs)
        new+='\n  rw ['+', '.join(hs)+']'
        out[f.name]=src.replace(old,new)
        delta+=len(new)-len(old)
        print(tag,len(names),len(chain))
assert len(out)==76
digest=sha256()
for name,s in sorted(out.items()):
    digest.update(name.encode()+b'\0'+s.encode()+b'\0')
if len(sys.argv)==2:
    dest=Path(sys.argv[1])
    dest.mkdir()
    for name,s in out.items():
        (dest/name).write_text(s)
print('pieces',pieces,'old',size,'new',sum(len(s.encode()) for f,s in out.items() if '_F' in f),'assembly-delta',delta)
print('sha256',digest.hexdigest())
