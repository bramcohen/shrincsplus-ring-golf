"""Compare two donor conventions using the frozen H report and TR1 totals."""
import hashlib, sys
from pathlib import Path
data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=="55cb93656c1da4ede18c5d3bc039ee1c13e96880a67b749ae2ffd717813da7f5"
rows = [r.split() for r in data.decode().splitlines()]
base = 96762.08742142665 - 5763.87 - 3083.94
for deduct in [0,5.76]:
    cost = base
    for code,n in [("9.2",147),("1.3.4",162)]:
        sample = [max(0,float(u)+float(s)-(deduct if code=="9.2" else 0)) for k,m,r,u,s in rows if k==code]
        price = n*sum(sample)/len(sample)
        print(code,deduct,price, min(sample)*n,max(sample)*n)
        cost += price
    print("TR4",cost,cost/2-36000)
    cost += 30452.08-39978.31217942665-804.84-1532.16-852.97-2600
    print("cuts",cost,cost/2-36000)
    print("60 lanes",cost+8127.552-6083.53+804.84)
    for fraction in [1,.95,.9]:
        print("required",fraction,cost-72000*fraction)
for cap in [12,20]:
    launches=(7485+cap-1)//cap+(500+cap-1)//cap+117
    c=30452.08+30610.545242+8050.45+5.76*launches-804.84-852.97-2600
    print("TR5",cap,c,(72000-c)/8431,(72000-c)/8431/4.46, c+8431*4.46)
