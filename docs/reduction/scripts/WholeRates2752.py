"""Rebuild section 3 and 6 CPU and memory calibration tables from queue evidence."""
import csv
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
from statistics import median
import re
import sys

PLAN = """
bounds 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedArithmetic01
bounds 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedArithmetic06
bounds 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedArithmetic12
bounds 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedArithmetic18
front 20261230T130524-opus-d1-front-sieve-r30 Uniform2752RetainedFrontMainR30
front 20261230T140631-opus-d1-front-sieve-rates Uniform2752RetainedFrontMainR66
front 20261230T130524-opus-d1-front-sieve-r30 Uniform2752RetainedFrontExtraR30
front 20261230T140631-opus-d1-front-sieve-rates Uniform2752RetainedFrontExtraR66
prefix P-20261230T144224-primary-warm-e1base Uniform2752RetainedPrefixLedger
prefix P-20261230T144224-primary-warm-e1base Uniform2752RetainedPrefixMatching
prefix P-20261230T144224-primary-warm-e1base Uniform2752RetainedPrefixSchedule
prefix P-20261230T144224-primary-warm-e1base Uniform2752RetainedPrefixVisit
ticks 20261229T234759-opus-h1-ijc2 Uniform2752InteriorBandTicks_q4
ticks 20261229T234759-opus-h1-ijc2 Uniform2752InteriorBandTicks_q12
ticks 20261229T234759-opus-h1-ijc2 Uniform2752InteriorBandTicks_q20
ticks 20261229T234759-opus-h1-ijc2 Uniform2752InteriorBandTicks_q28
rates 20261229T214818-bramcohen-w12-w12reland02 Uniform2754ChainWarmProofFourEvens
rates 20261229T223326-bramcohen-w12-w12warmfront Uniform2754ChainWarmProofFourRearChecks
rates 20261229T223326-bramcohen-w12-w12warmfront Uniform2754ChainWarmProofFourRootRates
rates 20261229T223326-bramcohen-w12-w12warmfront Uniform2754ChainWarmProofFourVerify0
walk 20261229T232916-bramcohen-w12-w12upper RetainWalkBudget2752
walk 20261229T232916-bramcohen-w12-w12upper RetainWalkEval2752
walk 20261229T232916-bramcohen-w12-w12upper RetainWalkGroups2752
walk 20261230T120857-bramcohen-w12-w12inputs-r Uniform2752WalkGuardGrid
late P-20261231T034501-primary-cwcut2 Uniform2754ChainLateProof
late P-20261231T034501-primary-cwcut2 Uniform2754ChainLateProofTicks
concrete 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedConcrete
rank 20261230T165608-bramcohen-w11-reader-retained-repair Uniform2752RetainedRankPacking
""".strip().splitlines()

def one(root,line):
    group,job,m = line.split()
    folder = root/job
    with (folder/'MANIFEST.tsv').open() as f:
        row, = [r for r in csv.DictReader(f,delimiter='\t') if r['module']==m]
    assert row['state']=='build'
    raw = (folder/(m+'.lean')).read_bytes()
    digest = sha256(raw).hexdigest()
    assert digest == row['sha256'] and (folder/(m+'.olean')).stat().st_size
    log = (folder/(m+'.log')).read_text()
    assert not re.search(r'error:|error\(|\bsorryAx\b|abnormally|memory_exception|uncaught exception',log)
    (wall,u,s), = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',log)
    rss, = re.findall(r'(\d+)\s+maximum resident set size',log)
    src = raw.decode()
    kinds = re.findall(r'(?m)^(?:@\[irreducible\] )?(?:(?:private|protected|noncomputable) )*(theorem|lemma|def) ',src)
    assert kinds == re.findall(r'\b(theorem|lemma|def)\b',src)
    th = kinds.count('theorem') + kinds.count('lemma')
    assert th > 0
    u,s = D(u),D(s)
    cpu = u+s
    body = max(D(0),u-3)+max(D(0),s-D('6.40'))
    return dict(group=group,job=job,module=m,source_B=len(raw),thm=th,defs=kinds.count('def'),
                user=u,system=s,rss_B=int(rss),cpu=cpu,body=body,wall=D(wall),sha256=digest)

def spread(xs):
    return '/'.join(f'{x:.6f}' for x in (min(xs),median(xs),max(xs)))

def emit(rows):
    header = list(rows[0])
    for unit in ['thm','source_B']:
        for field in ['cpu','body']:
            key=field+('_per_thm' if unit=='thm' else '_per_kB')
            header.append(key)
            for r in rows:
                r[key]=f"{r[field]*(1 if unit=='thm' else 1000)/r[unit]:.6f}"
    out = csv.DictWriter(sys.stdout,fieldnames=header,delimiter='\t',lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    print('group','n','charge','unit','pooled','min/median/max','max_rss_B',sep='\t',file=sys.stderr)
    for label in dict.fromkeys(r['group'] for r in rows):
        sample = [r for r in rows if r['group']==label]
        for charge in ('cpu','body'):
            for unit,factor in [('thm',1),('source_B',1000)]:
                pooled=sum(r[charge] for r in sample)*factor/sum(r[unit] for r in sample)
                rates=[r[charge]*factor/r[unit] for r in sample]
                print(label,len(sample),charge,'kB' if factor==1000 else unit,
                      f'{pooled:.6f}',spread(rates),max(r['rss_B'] for r in sample),sep='\t',file=sys.stderr)

if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('use python3 -I -B WholeRates2752.py BUILDS')
    rows=[one(Path(sys.argv[1]),line) for line in PLAN]
    assert len(rows)==len({r['module'] for r in rows})==28
    emit(rows)
