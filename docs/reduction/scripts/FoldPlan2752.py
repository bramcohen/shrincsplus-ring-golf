"""Conditional budget for common transition proofs. One count per family."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    r = runpy.run_path(str(Path(__file__).with_name('RoleComparison2752.py')))
groups = r['groups'].copy()
# Family names, proof design work units, equivalent carrier-sized files,
# equivalent terminal-sized files, compact data allowance in KiB.
plans = [
    ('Front', ['Front sieve','RetainedSelection'], 4, 15, 20, 512),
    ('Product', ['FinalP and ProductScalar'], 6, 32, 32, 512),
    ('Chain', ['Chain'], 5, 28, 32, 384),
    ('Arithmetic', ['RetainedArithmetic','RetainedDonor','RetainedRankPacking'], 5, 17, 30, 512),
    ('Interior', ['InteriorBand','InteriorFold'], 3, 15, 13, 128),
    ('First', ['LargeFirst','HighSource'], 4, 25, 15, 192),
    ('History', ['OrdinaryHistory','OutsideTriple'], 4, 23, 20, 128),
    ('Gap', ['IncompleteD','LatePrefix'], 3, 12, 14, 128),
    ('Replay', ['Cached execution','PairedHigh','PairedLow'], 3, 10, 12, 96),
]
initial = sum(groups.values())
budget = 9092+10708+26403+8762+6782+8*26403
rows=[]
for label,names,work,large,small,kib in plans:
    old=sum(groups.pop(n) for n in names)
    new=large*26403+small*10708+kib*1024
    budget+=new
    rows.append((label,old,new,old-new,work,(old-new)//work))
for row in sorted(rows,key=lambda x:-x[-1]):
    print(*row)
rest=sum(groups.values())
print('shared',9092+10708+26403+8762+6782+8*26403,'rest',rest,'initial',initial)
fts=budget+rest
print('fts',fts,'diff',fts-13569390,'saving',initial-fts,'gap',23542484+fts-2**25)
print('half',rest+budget//2,'double',rest+budget*2)
print(groups.most_common(14))
assert initial==34612900 and fts==16176355
for subset in (['Chain','Gap','First'],['Chain','Gap','First','Product','Interior']):
    print('restricted',subset,initial+272971-sum(row[3] for row in rows if row[0] in subset))
print('other roles',58155384-initial,'allowed',2**25-(58155384-initial))
