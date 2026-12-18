"""Compare the single-grid forecast with the *internal* late allowance in μG.

Run after compiling Uniform2754ChainPrefixProofOpenScalar.cpp. All prefix
masses and the side scan remain estimates. No workbook credit is implied.
"""
import argparse
import csv
import math
import subprocess
from fractions import Fraction
from zipfile import ZipFile
from pathlib import Path
from Uniform2753ProjectedCheck import charge, root
from Uniform2753GridSharing import profiles, projected, integer_envelope


def side_unit(executable):
    source = ''.join(' '.join(map(str, [g, (1+4/134)**(3*g+2)/5**(g+1)]+[0]*28))+'\n'
                     for g in range(1,29))
    out = subprocess.run([str(executable.resolve())],input=source,capture_output=True,
                         check=True,text=True)
    rows = list(csv.reader(out.stdout.splitlines()))
    assert [int(r[0]) for r in rows] == list(range(1,29))
    return math.fsum(float(r[3]) for r in rows)


def forecast(grid, executable):
    unit = side_unit(executable)
    allowance = 179102494/2**20
    # Dates 34..39 retain their individual archived prices.
    later = Fraction(0)
    bydate_cost = [0.0]*6
    keys = ['separate', 'uniform', 'scaled', 'rounded']
    totals = {j: {key: [0.0]*29 for key in keys} for j in (32,33)}
    cells = set()
    with ZipFile(root/'Uniform2753OpenData.zip') as archive, ZipFile(grid) as replay:
        for row in csv.DictReader(archive.read('coefficients.csv').decode().splitlines()):
            u,q,w = int(row['width']),int(row['load']),Fraction(row['weight'])
            if q < 7:
                continue
            assert (u,q) not in cells
            cells.add((u,q))
            name = f'unpruned_{u}_{q}'
            data = replay.read(name)
            assert data == archive.read('prefix/'+name)
            lines = replay.read(f'prof_{u}_{q}').decode().splitlines()
            bydate = {}
            for line in data.decode().splitlines():
                a,b,t,*values = line.split()
                assert (int(a),int(b),len(values)) == (u,q,q+1)
                bydate[int(t)-1] = list(map(Fraction, values))
            for j in range(34,40):
                amount = sum(x for _,x in charge(u,q,j+1,w,bydate[j]))
                later += amount
                bydate_cost[j-34] += float(amount)
            for j in totals:
                z = float(w)*2*min(1,2*q/2048)
                rows = list(profiles(lines,j,u,q,z))
                baseline = [z*float(f)*134**d for d,f in enumerate(bydate[j])]
                for d, target in enumerate(baseline):
                    assert math.isclose(math.fsum(m*p[d]*(134/2048)**d for m,p in rows),
                                        target,rel_tol=1e-9)
                cases = [baseline]+[integer_envelope(rows,baseline,a,r)
                                   for a,r in [(0,65536),(.8,65536),(.8,256)]]
                for key,case in zip(keys,cases):
                    for d,val in enumerate(case):
                        totals[j][key][d] += val
    assert cells == {(u,q) for u in [16,32,64] for q in range(7,29)}
    print('case,open32,open33,complete32_33,complete34_39,total,internal_room')
    for key in keys:
        peaks = [unit*max(totals[j][key]) for j in totals]
        early = sum(projected(totals[j][key]) for j in totals)
        total = sum(peaks) + early + float(later)
        print(key,*(f'{x:.9f}' for x in [*peaks,early,float(later),total,allowance-total]),sep=',')


        if key == 'scaled':
            import sys
            costs = [unit*max(totals[j][key])+projected(totals[j][key]) for j in totals] + bydate_cost
            optimum = sum(math.sqrt(c) for c in costs)**2
            print('contributions', costs, 'one merged forecast',optimum,file=sys.stderr)
            parts = [math.sqrt(c/optimum) for c in costs]
            print('fractions',parts,file=sys.stderr)
            for resolution in (256,4096,65536):
                upper=[math.ceil(a*resolution) for a in parts]
                use=sum(cost*sum(upper)/x for cost,x in zip(costs,upper) if x)
                print(resolution,upper,use,allowance-use,file=sys.stderr)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable',type=Path)
    parser.add_argument('--grid',type=Path,default=root/'Uniform2753GridData.zip')
    opt = parser.parse_args()
    forecast(opt.grid,opt.executable)
