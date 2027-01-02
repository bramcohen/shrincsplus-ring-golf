"""Transform the PC replay into a sparse projection pilot."""
import sys
from hashlib import sha256
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='464dfee66a35f9fb03f5348c218b47d72180c7615d05edf9a8b888b7e79f2c47'
def sub(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
sub('    return edges,guard','''    assert len(edges)==234 and all(edges.values())
    return edges,guard''')
sub('    word = sum(','''    flatKeys = {a for a,g in edges.items() if all(v==f for _,_,v,f,_,_ in g)}
    assert len(flatKeys)==18
    word = sum(''')
sub('        out = {}','''        @cache
        def compact(i,shape,k,d,m,role,older,start):
            a = 0
            for x in reversed(range(start,min(start+8,d+1))):
                v,p = contract(shape,k,x,d-x,m,role,older)
                assert p==0
                top = (v >> (2*B*i)) & (R-1)
                assert top < 1<<133
                a = (a << (2*B)) + top
            return a
        out = {}''')
sub('                    for m,role,older,shift,wt in terms:', '''                    extra = 0
                    for m,role,older,shift,wt in terms:''')
sub('                        if (key,shift) not in used:', '''                        groupKey = (shape,role,k,m)
                        if not edges.get(groupKey):
                            stats['empty']+=1
                            stats['emptySplits']+=width
                            continue
                        if groupKey in flatKeys:
                            stats['flat']+=1
                            stats['flatSplits']+=width
                            extra += wt*compact(*key)
                            continue
                        if (key,shift) not in used:''')
sub('                        v = (panel >> (off+TOP_SHIFT)) & (R**2-1)','''                        z = (extra >> (2*B*(x-start))) & (R**2-1)
                        v = ((panel >> (off+TOP_SHIFT)) & (R**2-1)) + z''')
sub('                        p = (panel >> off) & C.PANEL','''                        p = ((panel >> off) & C.PANEL) + z*C.ONES''')
sub('        bundle.cache_clear()', '''        compact.cache_clear()
        bundle.cache_clear()''')
print(s,end='')
