"""Post-cut WSR283 capacities in microseconds under WholeProfileWeights."""
from pathlib import Path
sheet=Path('docs/reduction/ReaderResourceRows2752.md').read_text()
def v(x):
    return int(x.strip().replace('−','-'))
rows={int(l.split('.')[1][:2]):tuple(v(x) for x in l.split('|')[-3:-1])
      for l in sheet.splitlines() if l.startswith('| W21.') and int(l.split('.')[1][:2]) in (55,62,63,64,65,66,71,74,75,79,80)}
solos=[65,66,71,74,75]
pool=[62,63,64,80]
ordinary=[634820000,188540000,7861740000]
heavy,other,failed,residual=7866634815,18552925185,1325220000,24211115204
assert sum(ordinary)+heavy+other+failed+residual==60640995204
def run(add):
    sales=pool+add
    x=-sum(rows[k][1] for k in sales)*10**6
    y=-sum(rows[k][1] for k in solos)*10**6
    e=rows[55][1]*10**6
    size=sum(rows[k][0] for k in sales+solos+[55])
    print('x y e bytes',x,y,e,size)
    body=sum(ordinary)+heavy-y+other-x+failed+residual+e
    print('body',body, 'TR cap',(72000000000-68895733065+x+y-e)//18800000)
    for serial in [6774910000,8100130000,heavy+failed]:
        room=72000000000-18800000*283-body-(serial-y+e)
        print('D margin guardNeed ppmBody ppmOrd ppmResidual launches',serial,room,
              max(0,450000000-room),*[room*10**6//(2*c) for c in [body,sum(ordinary),residual]],
              283+room//18800000)
run([])
run([79])
