"""Group terminal edges by next center count before the two packed products."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='9b509bb06a3269b56e863d0a1e3e4e1db5feef374fd89b60c17e1eb0bdabe22b'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
sub('    @cache\n    def fees(q):','''    grouped={}
    for key,es in edges.items():
        if key[0]!=5:
            continue
        gs={}
        for a,b,v,f,poly,n in es:
            row=gs.setdefault(a+b,[a,b,0,0,0,0])
            for i,val in enumerate((v,f,poly,n),2):
                row[i]+=val
        grouped[key]=list(gs.values())
        stats['shape5']+=len(es)
        stats['shape5Grouped']+=len(gs)

    @cache
    def fees(q):''')
sub('    return edges,guard','    return (edges,grouped),guard')
sub('    assert mode in','    edges,grouped=edges\n    assert mode in')
sub('            dense = acc = 0','''            if j==10:
                stats['original']+=len(group)
                stats['oldNonzero']+=sum(bool(row[4]) for row in group)
                byTotal={}
                for a,b,*_ in group:
                    val=packed[k+m-a-b,y+b,a,x,older]
                    assert byTotal.setdefault(a+b,val)==val
                group=grouped.get((shape,role,k,m),())
                stats['reduced']+=len(group)
                stats['newNonzero']+=sum(bool(row[4]) for row in group)
            dense = acc = 0''')
print(s,end='')
