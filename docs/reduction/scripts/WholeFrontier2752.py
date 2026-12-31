"""Volume lower bound and serial packings with larger ordinary bundles."""
from pathlib import Path
import runpy,sys
# Share the exact WSR cost vector without emitting the original plans.
z=runpy.run_path(str(Path(__file__).with_name('WholeSerial2752.py')))
cost,prefix,G=z['cost'],z['prefix'],z['G']
for threshold in (2,3):
    S={m for m,c in cost.items() if c>=threshold*G or m.startswith((prefix+'ScalarCells',prefix+'FullLowShape'))}
    ordinary=sum(c for m,c in cost.items() if m not in S)
    minimum=len(S)+(ordinary+13*G-1)//(13*G)
    print('floor',threshold,len(S),ordinary,minimum)
    for n in (minimum,):
        for launch in (9.4,8.87):
            print('base',launch,(60640.995204+6774.91)/2+n*launch,(60640.995204+6774.91+1325.22)/2+n*launch)
for cap,limit in ((96,11),(120,10),(144,12),(192,13),(256,13)):
    z['run'](3,cap,limit)
