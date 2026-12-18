import math,sys,os
from pathlib import Path
M={}
for row in open('/tmp/repairexact/sheets.tsv'):
 q,b,m,k,h,v=map(int,row.split())
 if b==40 and m==0:M[k,h]=((v%2**42)<<(v>>42))
v40=[sum(math.comb(n,k)*M[k,n-k] for k in range(n+1))/2**128/math.factorial(n) for n in range(78)]
os.environ.update(LOW_TIERS='1',PROJECTED_TSV='/tmp/repairexact/projected42.tsv')
sys.path.insert(0,os.getcwd())
sys.argv=['Uniform2754ChainDetailedHigh.py','visit5','28,32,36,40','/tmp/primal40']
src=Path(sys.argv[0]).read_text().replace('if projected:return {36:','if projected:return {40:v40,36:').replace('if b not in (28,32,36)','if b not in (28,32,36,40)')
exec(src)
