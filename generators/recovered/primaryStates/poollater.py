from pathlib import Path
import csv
source=Path('Uniform2754ChainPrefixProofLow.py').read_text()
src=source[:source.index("    for r in csv.DictReader(open(f'")]+"""
    from Uniform2754ChainOrderedProofNativeBlocked import total
    for u in (16,32,64):
        for b in range(last+1,11):states[u,b].clear()
        for kk in states[u,last]:states[u,last][kk]=0
        for k in range(n+1):
            for i in (0,1):
                for r in range(n-k+1):
                    key1=('other',i,k,r,0,0,0)
                    for j in range(last+1,11):states[u,j][key1]=0
    prices={}
    for row in csv.DictReader(open(f'Uniform2754ChainOrderedProofNativeQ{n}Rounded.csv')):
        if row['kind']=='other':
            b,i,k,x,c,num=[int(row[s]) for s in ('b','i','k','x','c','numerator')]
            prices.setdefault((4*b+c,i,k),{})[x]=num
    for p in range(32,44):
        for key1 in states[16,8]:
            _,i,k,r,_,_,_=key1
            opts=prices.get((p,i,k),{})
            x=min((a for a in opts if a>=r),default=None)
            if x is None:
                val=total(p+1,n,(k,n-k,0,0,0,0,0),i,False,16)
            else: val=opts[x]
            for u in (16,32,64):end[u,p][key1]=val
"""+source[source.index('    out=[]'):]
ns={'__name__':'trial'}
exec(src,ns)
for last in (1,2,3,4,5,6,7):
 ns['last']=last
 print('last',last)
 for n in (4,5,6):ns['price'](n,Path('/tmp/primaryStates'),state_file='/tmp/native45states.csv' if n<6 else 'Uniform2754ChainPrefixProofStates.csv')

