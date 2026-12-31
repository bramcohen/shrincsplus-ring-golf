"""Design ceilings for unwritten reduction rows, with no linked credit."""
from pathlib import Path
import re
ceilings = {1: 96000, 2: 24000, 4: 222000, 5: 145000, 9: 65000}
rows = {}
for line in (Path(__file__).parents[1] / "StepCensus2752.md").read_text().splitlines():
    r = line.strip("| ").split(" | ")
    if len(r) < 8 or r[3] != "4":
        continue
    m = re.search(r" · FS (\S+) (\d+) B /", r[7])
    if m and not m[1].startswith("Z") and int(r[0].split(".")[0]) in ceilings:
        assert r[0] not in rows
        rows[r[0]] = int(m[2])
for k, cap in ceilings.items():
    group = [b for i, b in rows.items() if i.split(".")[0] == str(k)]
    print(k, len(group), sum(group), cap, sum(group) - cap)
assert len(rows) == 1310 and sum(rows.values()) == 1246076
delta = sum(rows.values()) - sum(ceilings.values())
print("total", len(rows), sum(rows.values()), sum(ceilings.values()), delta)
print("scenario", 35110484 - delta, 35110484 - delta - 2**25)

# Optional raw source measurements on the indicated stacks.
import subprocess
import sys
if '--direct' in sys.argv:
    def total_size(ref, paths):
        data = ''.join(ref+':'+p+'\n' for p in paths)
        sizes = subprocess.check_output(['git','cat-file','--batch-check=%(objectsize)'],
                                        input=data,text=True).splitlines()
        assert len(sizes) == data.count('\n')
        return sum(map(int,sizes))
    def size(ref, path):
        return int(subprocess.check_output(['git','cat-file','-s',ref+':'+path]))
    def files(ref, names):
        return sum(size(ref,'src/'+n+'.lean') for n in names.split())
    def change(base, tip):
        def paths(kind, ref):
            out=subprocess.check_output(['git','diff','--no-renames','--name-only',
                '--diff-filter='+kind,base,tip,'--','src']).decode().splitlines()
            return total_size(ref,(p for p in out if p.endswith('.lean')))
        return paths('AM',tip)-paths('DM',base)
    assert change('e4b11afe7','f5eb03ca3') == (
        change('e4b11afe7','5748845e0') + change('5748845e0','f5eb03ca3'))
    measures=[
        ('1',96000,files('2033e2717','ReaderCarryOwner2752 Uniform2752ReaderFixedLog Uniform2752ReaderPhysicalUniform Uniform2752ReaderRecordedUniform Uniform2752ReaderVisitedUniform')+
            files('2033e2717','ReaderMeasureDescent2752')-files('09fb8e3a4','ReaderMeasureDescent2752')+
            files('a35feb8ff','Uniform2752NoncePoolScore')),
        ('4',222000,files('a35feb8ff','Uniform2752ReaderSourceSplit')),
        ('5.0-1',31000,change('5ea4461d9','09fb8e3a4')),
        ('5.2-3',21000,change('09fb8e3a4','10bf0118d')),
        ('5.4-6',14000,change('10bf0118d','711dfa15e')),
        ('5.7',41000,change('711dfa15e','e4b11afe7')+30),
        ('5.8',26000,change('3d72564d9^','3d72564d9')),
        ('5.9',12000,change('3d72564d9','ef8f0414e')),
        ('5.ranks',0,change('e4b11afe7','5748845e0')),
        ('5.traced',0,change('5748845e0','f5eb03ca3')),
        ('9.gate',12000,change('48f281f1c^','48f281f1c')+change('1af747d8e','4bd0292a0')),
        ('9.2',12000,change('25aac4164','1af747d8e')),
        ('9.3',6000,change('f5eb03ca3','599254744')),
        ('9.4',23000,change('599254744','c8962d076')),
        ('9.5',12000,change('c8962d076','25aac4164'))]
    for name,cap,n in measures:
        print(name,cap,n,cap-n)
    n=sum(n for name,cap,n in measures if name.startswith('5.'))
    print('5',145000,n,145000-n)
    n=sum(n for name,cap,n in measures if name.startswith('9.'))
    print('9',65000,n,65000-n)
    n=sum(n for _,_,n in measures)
    print('partial',552000,n,552000-n)
    print('optional mask',files('0ed8bff50','SignLogInstalledGridMask2752'))
