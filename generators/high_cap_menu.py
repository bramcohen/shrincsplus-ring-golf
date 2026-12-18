"""Group the 66-point upper grid by summing its integer coefficients."""
import csv
from pathlib import Path
def menu(grid):
    path=Path(__file__).resolve().parent/'high_joint.csv'
    data=list(csv.reader(path.open()))[1:]
    def table(g):return {(int(u),int(q)):int(w)for n,u,q,w,*_ in data if n==str(g)}
    base=table(66)
    if grid=='14':ends=sorted(set(table(13))|{(16,48)})
    elif grid=='32':ends=sorted(set(table(30))|{(16,52),(16,60)})
    else:return table(grid)
    weights=dict.fromkeys(ends,0)
    for (u,q),w in base.items():weights[next((v,t)for v,t in ends if u==v and t>=q)]+=w
    return weights
