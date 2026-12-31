"""Arithmetic for the joint scenarios. Run with S sizes.tsv and lead-build."""
import csv
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import sys

D = Decimal
GiB = 2**30
s, lead = map(Path, sys.argv[1:])
c = lead / 'reports/capsplit3_costs.tsv'
logs = lead / 'buildq/builds/P-20261230T032701-primary-capsplit3'
assert sha256(s.read_bytes()).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
assert sha256(c.read_bytes()).hexdigest() == 'f8a9932d62161e919d8fd20cc582fcf2b0db05db234c7da79ec6685da8837c11'


def read(path):
    with path.open() as fp:
        return {r['module']: r for r in csv.DictReader(fp, delimiter='\t')}


sizes = read(s)
cost = read(c)
amount = sum(int(r['bytes']) for r in sizes.values())
assert amount == 53042366
start = amount - 538254 - 8203072 - 569136
family = [1564, 909, 860, 1414, 277, 337, 607, 291, 205, 192, 250, 576,
          166, 148, 97, 618, 477, 169, 122, 363]
assert sum(family) == 9642
residual = start - 1000 * sum(family) - 128000
for label, value in [('S11', start), ('20 plus image', residual),
                     ('replace End', residual + 1414000 - 1111862 - 468165),
                     ('fold', residual + 1414000 - 1111862 - 468165 - 93083),
                     ('route and salt', residual + 1414000 - 1111862 - 468165 - 93083
                      + 576000 - 798582 - 10353)]:
    print(label, value, value - 32 * 2**20)

removed = re.compile(r'(?:Uniform2752FinalPProductCell|ProductScalar)(?:6_16|7_16|8_16|9_32|10_32|11_32|26_32)(?![0-9])')
overlap = sizes.keys() & cost.keys()
pruned = {m for m in overlap if removed.match(m)}
clean = {m for m in overlap - pruned if cost[m]['rc_ok'] == 'True'}

product = {m for m in cost if m.startswith('Uniform2752FinalPProduct')
           and not removed.match(m) and cost[m]['rc_ok'] == 'True'}
peak, cpu = {}, {}
for m in sorted(product):
    log = (logs / (m + '.log')).read_text()
    peak[m] = int(re.findall(r'(\d+)\s+maximum resident set size', log)[-1])
    cpu[m] = sum(map(D, re.findall(r'([\d.]+) user\s+([\d.]+) sys', log)[-1]))
assert sum(cpu.values()) == D('83832.01')
solo = {m for m in product if peak[m] > 10*GiB}
print(len(product), len(solo), sum(cpu[m] for m in solo))
print('largest two GiB',sum(sorted(peak.values())[-2:])/GiB)
print('controlled peak',max(max(peak.values()), 2*max(peak[m] for m in product-solo))/GiB)
for m in sorted(solo):
    print(m, cpu[m], peak[m], peak[m]/GiB)
worker = sum(cpu.values()) + D(11623) + D('2694.082932') + 3920 - D('42.53485') + 6000 + D('6083.53')
worker += D('798.36') - D('460.80') - D('120.11')/81 - D('3.61')
print('ideal', worker, worker/2, worker/2 - 36000)
serial = sum(cpu[m] for m in solo)
print('exclusive', (worker + serial)/2, (worker + serial)/2 - 36000)
print('exclusive Product only', (sum(cpu.values())+serial)/2)
goal = (5328296*60 + 1676323*60 + 577281*50 + 553465*30)/D(10000)
print('redesign', goal, 72000 - worker + goal - (1950-600-100+5+20+15+16+30+2+100))
print('missing names', len(product - sizes.keys()))

assert value == 33469859
assert {'SignImage2752','SignLogCode2752'} <= sizes.keys()
for label, extra in [
    ('PB', 3476094-1600000-1564000),
    ('radius', 2568924-1406363-128000-860000),
    ('trim blocks', 735121-512274),
    ('trim rows', 281667-43509),
    ('outside', 51899-10981),
    ('sign blocks', 39089-2048),
    ('spacing', 307705//2),
    ('open and options', 148665+35958-32*766-97565),
    ('unused expected', 27576+86769),
    ('stripe', 140562+78890),
    ('rim bucket', 229006-169000),
    ('edge block', 44149-8386),
    ('scalar suffix', 282582-113033-24549),
    ('residual proof', 111203-61203),
    ('residual names', 83428//2),
    ('operators', 122939//2),
]:
    value -= extra
    print(label, extra, value, 32*2**20-value)
rank = [int(r['bytes']) for m,r in sizes.items() if m.startswith('Uniform2752FinalPProductRankCertK_')]
assert (len(rank),sum(rank)) == (115,360904)
assert value == 31500093
for label,extra in [
    ('Suspend rank slice estimate', -363000),
    ('Scalar words after suffix', 90000),
    ('Load blocks after row 16', 40000),
    ('Trim profiling commands', 35000),
    ('Shared noncomputable sections', 9386),
    ('ChainRim and Outside scopes', 18280),
    ('Redundant Alt branches', 14000),
    ('MorePairs diagnostic', 108000),
]:
    value -= extra
    print(label,extra,value,32*2**20-value)
value += 291000
print('Exclude SS8',-291000,value,32*2**20-value)
assert value == 31839427
owner = sum([6560036,3151861,585352,1194,1266969,3519])
assert owner == 11568931
assert 11583518 - owner == 14587
for scenario, extra in [('owner',owner), ('four',11583518), ('all cited with HT',15292628-2144396)]:
    total = value + extra + 12288
    print(scenario,total,total-32*2**20)
room = D('6897.5847575') - D('1043.53')
print('no LC room', room, 'PB rounded deficits', [v-room for v in (34769,39979,47436)])

for model, area in [('mixed regular', '10410.47'), ('mixed aligned sparse', '8988.25'),
                    ('variable 150', '8127.552'), ('variable 300', '8914.858')]:
    print(model, 'area CPU', area, 'optimistic and central gaps',
          [v-room + D(area)-D('6083.53') for v in (34769,39979)])

for a,b in [('1.5','1'), ('2','1.5'), ('3','2')]:
    x = D('8930.18') + D('1914.59') + D('.20')*D('17238.08') + 3000 + D('55749.16')*(
        D('.5')*D(a)*65462/64080*77246/844460 + D('.25')*89283/376365
        + D('.25')*D(b)*62480/62208*1324128/4572309)
    y = x + (x-D('11939.73'))/32
    print('paired', a, b, y, 'deficit', y-room, 'mixed variable', y-room+D('8127.552')-D('6083.53'))
