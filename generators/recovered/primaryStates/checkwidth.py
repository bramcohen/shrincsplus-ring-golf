from pathlib import Path
d=Path('/tmp/primaryStates/fullcells')
for q in range(7,29):
 def menu(u):
  rows={}
  with (d/f'qm{q}u{u}.csv').open() as f:
   next(f)
   for row in f:
    rest=row.split(',',2)[2]
    if rest[0] in '01234':continue
    key,cut=rest.rsplit(',',1)
    rows[key]=cut.strip()
  return rows
 base=menu(16)
 for u in [32,64]:
  trial=menu(u)
  missing=trial.keys()-base.keys()
  diff=sum(base[k]!=trial[k] for k in trial.keys()&base.keys())
  print(q,u,len(base),len(trial),len(missing),diff,next(iter(missing),'-'),flush=True)
