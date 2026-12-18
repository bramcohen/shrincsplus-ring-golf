from pathlib import Path
s=Path('/tmp/primaryStates/packetmax.py').read_text()
s=s.replace(' costs=[0.]*7',' budgets={(ng,a):[0.]*29 for ng in (1,2,3,4) for a in (0,.25,.5,.75,1)}')
s=s.replace('   cell=[0.]*29','   packets=[];cell=[0.]*29')
s=s[:s.index('    for i,w in enumerate')]+'    packets.append((p,m))\n'+s[s.index('   vals='):]
s=s[:s.index(' if count:')]+'''
   for (ng,a),tot in budgets.items():
    scales=[max(1e-14,x/max(cell))**a for x in cell]
    for l in range(ng):
     ds=range((q+1)*l//ng,(q+1)*(l+1)//ng)
     charge=sum(m*max(p[d]/scales[d] for d in ds) for p,m in packets)
     for d in ds:tot[d]+=charge*scales[d]
 print(j,count,max(V))
 for ng in (1,2,3,4):print(ng,[round(max(t)/max(V),4) for (n,a),t in budgets.items() if n==ng])
'''
exec(s)
