"""Rewrite intermediate sums. Arguments are private source, output directory, stripe suffixes."""
from pathlib import Path
import hashlib
import re
import sys

src,out=map(Path,sys.argv[1:3])
out.mkdir(exist_ok=True,parents=True)
base='Uniform2754RimArithmeticReducedStripe'
for key in sys.argv[3:]:
    raw=(src/(base+key+'.lean')).read_bytes()
    text=raw.decode()
    if key=='Saved':
        def step(m):
            name=m[4]
            original=(src/(base+name[6:11]+'.lean')).read_text()
            value=re.search('theorem '+name+r' : .* = (0x\w+) :=',original)[1]
            assert int(m[2],0)==int(value,0)
            return m[1]+'(stripeRhs '+name+')'+m[3]+name
        text,c=re.subn(r'^(private def step\d+ := save .*? )(0x\w+)(\nprivate theorem ok\d+ .*?)(StripeLate\dc\d)',step,text,flags=re.M)
        assert c==28
        text=text.replace('private def step1 :=','private def stripeRhs {a b : ℤ} (_ : a = b) := b\nprivate def step1 :=')
    else:
        sums={}
        for line in text.splitlines():
            if line.startswith('  chunk ') or line.startswith('private theorem sum'):
                col,h,i,m,v=re.search(r' (\d+) (\d+) (\d+) (\d+) = \(?(-?0x\w+|-?\d+)\)?',line).groups()
                col,i,m,v=int(col),int(i),int(m),int(v,0)
                if line.startswith('  '):
                    sums[col,i+m]=sums.get((col,i),0)+v
                else:
                    assert i==0 and sums[col,m]==v
        text,c=re.subn(r'^  (chunk [^=\n]+) = \(?(-?0x\w+|-?\d+)\)?',r'  \1 = (eval% (\1))',text,flags=re.M)
        text,n=re.subn(r'^private theorem (sum\w+) : chunk .* := glue ',r'private def \1 := glue ',text,flags=re.M)
        assert c==n+4 and c>4,(key,c,n)
        text='import Mathlib.Tactic.Eval\n'+text
    names=re.findall(r'^(?:private )?theorem (\w+)',text,re.M)
    text=re.sub(r'^#print axioms .*$', '\n'.join('#print axioms '+x for x in names),text,flags=re.M)
    assert text.count('#print axioms')==len(names)
    assert re.findall('^theorem .*',raw.decode(),re.M)==re.findall('^theorem .*',text,re.M)
    (out/(base.replace('Stripe','Totals')+key+'.lean')).write_text(text)
    print(key,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),c,len(names))
