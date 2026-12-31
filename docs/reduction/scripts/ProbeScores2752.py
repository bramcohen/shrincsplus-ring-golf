"""Compare one complete fresh timing batch with the frozen forecasts."""
import csv
from decimal import Decimal as D
from hashlib import sha1, sha256
from io import StringIO
from pathlib import Path
import re
import sys

HEADER = 'module source wall user system peak status'.split()
PILOTS = {
    'WholePilotB003': ('4a65b1722e4a1f91347a6411c8183ec3c89987c769fcd2dbff76c519f951d028', '19.26', '42.10'),
    'WholePilotB032': ('54b451354791e85f23209a556b811dcd4b614d345777cee8c86996d8c7ddb488', '32.60', '86.34'),
    'WholePilotB009': ('29df4532d0b23c52d9709f09adfbc0860dafbeb9bb6e819bc9fa12967198f7eb', '51.16', '147.88'),
}


def forecasts(mode):
    if mode == 'pilot':
        return {name: (h, D(a)-D('9.4'), D(b)-D('9.4')) for name, (h,a,b) in PILOTS.items()}
    if mode not in ('forty','fortyb'):
        raise ValueError('use forty, fortyb or pilot')
    note = Path(__file__).resolve().parents[1] / 'Untimed2752.md'
    block = note.read_text().split('## Choosing forty probes')[1].split('## Replay')[0]
    lines = [s for s in block.splitlines() if re.match(r'^\| \d+ \|', s)]
    if sha256('\n'.join(lines).encode()).hexdigest() != '13b2b259f06d8055a6c5da7ba219e00f9d249c5d86390e7264dc9d0ea9e8bd62':
        raise ValueError('forecast table changed')
    result = {}
    for line in lines:
        _, rank, name, h, price, *_ = map(str.strip, line.split('|'))
        result[name.strip(chr(96))] = (h, D(price), D('0.58'))
    return result


def launch(directory, name, record):
    if record['state'] != 'build':
        raise ValueError(f'{name} was cached')
    source = (directory / (name+'.lean')).read_bytes()
    if sha256(source).hexdigest() != record['sha256']:
        raise ValueError(f'{name} source differs from manifest')
    trace = (directory / (name+'.trace')).read_text().strip()
    if not trace or trace != record['trace'] or not (directory / (name+'.olean')).stat().st_size:
        raise ValueError(f'{name} missing artifact or wrong trace')
    log = (directory / (name+'.log')).read_text()
    if re.search(r'terminated abnormally|memory_exception|uncaught exception|error:|error\(|\bsorryAx\b|non-zero status', log):
        raise ValueError(f'{name} failed')
    (w,u,s), = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',log)
    peak, = re.findall(r'(\d+)\s+maximum resident set size',log)
    commands = re.findall(r'^\s*#print axioms (\S+)',source.decode(),re.M)
    results = re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    if len(commands) != len(results):
        raise ValueError(f'{name} missing or extra axiom reports')
    for command,(decl,axioms) in zip(commands,results):
        if decl != command and not decl.endswith('.'+command):
            raise ValueError(f'{name} unexpected declaration {decl}')
        if axioms and {a.strip() for a in axioms.split(',')} - {'propext','Quot.sound','Classical.choice'}:
            raise ValueError(f'{name} unexpected axioms for {decl}')
    blob = sha1(b'blob %d\0'%len(source)+source).hexdigest()
    return (name,blob,w,u,s,peak,'fresh-pass')


def read_job(directory, plan, mode):
    if mode not in ('forty','fortyb'):
        raise ValueError('use the three-job report for pilots')
    report = (directory / 'build.out').read_text()
    if not re.search(r'^built \d+ failed 0 ', report, re.M):
        raise ValueError('missing successful job summary')
    with (directory / 'MANIFEST.tsv').open() as f:
        records = [r for r in csv.DictReader(f, delimiter='\t') if r['module'] in plan]
    if len(records) != len(plan) or {r['module'] for r in records} != set(plan):
        raise ValueError('missing or duplicate manifest entries')
    data = StringIO()
    writer = csv.writer(data,delimiter='\t')
    writer.writerow(HEADER)
    for record in records:
        writer.writerow(launch(directory, record['module'], record))
    data.seek(0)
    return parse_batch(data, plan, mode)


def read_batch(path, plan, mode=None):
    if path.is_dir():
        return read_job(path,plan,mode)
    with path.open() as src:
        return parse_batch(src,plan,mode)


def parse_batch(src,plan,mode):
    rows = {}
    reader = csv.reader(src, delimiter='\t')
    if next(reader, None) != HEADER:
        raise ValueError('unexpected fields')
    for name, h, wall, user, system, peak, status in reader:
        if name in rows or name not in plan or status != 'fresh-pass':
            raise ValueError(f'duplicate, unknown or unscored module {name}')
        prefix = plan[name][0]
        size = 64 if len(prefix) == 64 else 40
        if len(h) != size or (mode != 'fortyb' and not h.startswith(prefix)) or not re.fullmatch('[0-9a-f]+', h):
            raise ValueError(f'wrong source for {name}')
        w,u,s = map(D, (wall,user,system))
        if not all(v.is_finite() and v >= 0 for v in (w,u,s)) or not w or not u+s or int(peak) <= 0:
            raise ValueError(f'invalid timing for {name}')
        rows[name] = (h,w,u,s,int(peak),max(0,u-3)+max(0,s-D('6.4')))
    if rows.keys() != plan.keys():
        raise ValueError(f'missing {sorted(plan.keys()-rows.keys())}')
    if mode in ('forty','fortyb'):
        ids = ''.join(f'{n} {rows[n][0]}\n' for n in sorted(rows))
        expected = {'forty':'392a78bfba3e3859ce57f27e33ea233f4694914a0f851973721b9e94224f68bc',
                    'fortyb':'22b51a700c2e9d1a2e5ace989abaddb06b06a33da0ed17e6c5e6e507af1dc73c'}
        if sha256(ids.encode()).hexdigest() != expected[mode]:
            raise ValueError('wrong source batch')
    return rows


def report(mode, path, plan, rows):
    a,b = ('TR6','TR7') if mode == 'pilot' else ('Fit','Flat')
    if not path.is_dir():
        print(path.name)
    print(f'| Module | Wall s | User s | System s | Peak B | Body s | {a} s | {b} s | {a} − body | {b} − body |')
    print('|---|' + '---:|'*9)
    for name, (_,p,q) in plan.items():
        _,w,u,s,r,t = rows[name]
        print(f'| {name} | {w} | {u} | {s} | {r} | {t} | {p} | {q} | {p-t} | {q-t} |')
    total = sum(row[-1] for row in rows.values())
    print('body', total, 'raw CPU', sum(row[2]+row[3] for row in rows.values()),
          'max process RSS', max(row[4] for row in rows.values()))
    for j,label in enumerate((a,b), 1):
        e = [plan[n][j]-rows[n][-1] for n in plan]
        print(label,'predicted',total+sum(e),'bias sum',sum(e),'absolute total error',abs(sum(e)),
              'MAE',round(sum(map(abs,e))/len(e),4),'RMSE',round((sum(x*x for x in e)/len(e)).sqrt(),4))


def contrast(root, jobs):
    """Score available pilots separately, never certify an incomplete batch."""
    def lines(file, digest):
        raw = (root/file).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError(file)
        return [r.split() for r in raw.decode().splitlines()]

    price = {(n,h):D(t) for n,h,g,t in lines('price',
        '5a3c927db7191254ceca5b449a6549055080c64491bcdd484d8229f4eb97be46')}
    members = lines('members',
        'a9a36bea83ba2d35a6de67168fc06ded39751c030298e691dc76bf311418b5a8')
    for name in PILOTS:
        group = [(n,h,int(b),int(c)) for k,n,h,b,c in members if name=='WholePilot'+k]
        print(name,len(group),sum(b for n,h,b,c in group),
              sum(c for n,h,b,c in group),sum(price[n,h] for n,h,b,c in group))
    seen = set()
    for directory in jobs:
        with (directory/'MANIFEST.tsv').open() as src:
            record, = [r for r in csv.DictReader(src,delimiter='\t') if r['module'] in PILOTS]
        name = record['module']
        summary = (directory/'build.out').read_text()
        if name in seen or not re.search(r'^built \d+ failed 0 ',summary,re.M):
            raise ValueError('duplicate or unfinished pilot')
        seen.add(name)
        if record['sha256'] != PILOTS[name][0]:
            raise ValueError('different pilot')
        counts = dict(zip(PILOTS,(21,60,66)))
        source = (directory/(name+'.lean')).read_text()
        if len(re.findall(r'^\s*#print axioms ',source,re.M)) != counts[name]:
            raise ValueError('different probe count')
        _,_,w,u,s,r,_ = launch(directory,name,record)
        print(name,w,u,s,r,D(u)+D(s),max(0,D(u)-3)+max(0,D(s)-D('6.4')))
    if len(jobs)==1:
        return name,members,(D(u),D(s),int(r))


def control(root, merged, separate):
    from collections import Counter
    name, members, observed = contrast(root,[merged])
    shard = name[-4:]
    if shard not in ('B003','B032'):
        raise ValueError('unsupported control')
    if not re.search(r'^built \d+ failed 0 ',(separate/'build.out').read_text(),re.M):
        raise ValueError('incomplete control')
    with (separate/'MANIFEST.tsv').open() as f:
        records = list(csv.DictReader(f,delimiter='\t'))
    index = {r['module']:r for r in records}
    if len(index)!=len(records):
        raise ValueError('duplicate manifest entry')

    def probes(directory, module):
        pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        matches = re.findall(pattern,(directory/(module+'.log')).read_text())
        return Counter((n,tuple(sorted(a.strip() for a in names.split(',') if a.strip()))) for n,names in matches)

    separate_reports = Counter()
    readings = []
    for key,n,h,b,c in members:
        if key != shard:
            continue
        source = (separate/(n+'.lean')).read_bytes()
        suffix = f'-- probe orig{shard[1:]} 1231\n'.encode()
        raw = source[:int(b)]
        if sha1(b'blob %d\0'%len(raw)+raw).hexdigest() != h:
            raise ValueError('different original '+n)
        if source != raw+(b'' if raw.endswith(b'\n') else b'\n')+suffix:
            raise ValueError('different control comment '+n)
        _,_,w,u,s,r,_ = launch(separate,n,index[n])
        separate_reports.update(probes(separate,n))
        readings.append((D(u),D(s),int(r)))
    if separate_reports != probes(merged,name):
        raise ValueError('axiom reports differ')

    def costs(values):
        gross = sum(u+s for u,s,r in values)
        clipped = sum(max(0,u-3)+max(0,s-D('6.4')) for u,s,r in values)
        return gross,clipped,max(r for u,s,r in values)

    a,b,peak = costs(readings)
    x,y,rss = costs([observed])
    print('Separate count, CPU, clipped, peak',len(readings),a,b,peak)
    print('Merged minus separate CPU, clipped, peak',x-a,y-b,rss-peak)
    print('Break-even uniform launch CPU',(a-x)/(len(readings)-1))


def import_pair(mode, control, treatment):
    from statistics import median
    digest = {'i14':'5e2951c50277086150fbe6184ee1d7a068f4964a37c291820142fc05d4ccfbf3',
              'i15':'a17bf8313e9f7835d5fc5235b7a20345ea91c4c73fe237213faa85eee5019223'}
    names = 'Alias29PortProb Expand Uniform2752CoupledExchange Uniform2752PlayerPathCount Uniform2752SpillTail'.split()
    if mode=='i15':
        names += ['ReaderPMCopies2752','ReaderPMTuple2752']
    names += ['Uniform2752MarkedTail','Uniform2752ReaderExchange']
    manifests = []
    for directory in (control,treatment):
        if not re.search(r'^built \d+ failed 0 ',(directory/'build.out').read_text(),re.M):
            raise ValueError('failed or incomplete import arm')
        with (directory/'MANIFEST.tsv').open() as f:
            rows = list(csv.DictReader(f,delimiter='\t'))
        index = {r['module']:r for r in rows}
        if len(index)!=len(rows):
            raise ValueError('duplicate manifest entry')
        manifests.append(index)
    encoded = ''.join(n+' '+manifests[0][n]['sha256']+' '+manifests[1][n]['sha256']+'\n' for n in names)
    if sha256(encoded.encode()).hexdigest()!=digest[mode]:
        raise ValueError('different import arms')
    deltas = []
    for n in names:
        pair = []
        for d,manifest in zip((control,treatment),manifests):
            _,_,w,u,s,peak,_ = launch(d,n,manifest[n])
            pair.append((D(u),D(s),D(u)+D(s),D(w),int(peak)))
        deltas.append([b-a for a,b in zip(*pair)])
    print('Treatment minus control: user, system, CPU, wall, peak bytes')
    for n,row in zip(names,deltas):
        print(n,*row)
    print('Summed process CPU, median peak change',sum(r[2] for r in deltas),median(r[4] for r in deltas))


if __name__ == '__main__':
    if len(sys.argv)==4 and sys.argv[1] in ('i14','i15'):
        import_pair(sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3]))
        raise SystemExit(0)
    if len(sys.argv)==5 and sys.argv[1]=='control':
        control(*map(Path,sys.argv[2:]))
        raise SystemExit(0)
    if len(sys.argv)>=3 and sys.argv[1]=='contrast':
        contrast(Path(sys.argv[2]), list(map(Path,sys.argv[3:])))
        raise SystemExit(0)
    if len(sys.argv) not in (3,4):
        raise SystemExit('usage: ProbeScores2752.py forty|fortyb|pilot baseline.tsv [rerun.tsv]')
    mode = sys.argv[1]
    plan = forecasts(mode)
    paths = list(map(Path,sys.argv[2:]))
    batches = [read_batch(path,plan,mode) for path in paths]
    if len(batches)==2:
        x,y = batches
        if any(x[n][0] != y[n][0] for n in plan):
            raise ValueError('different sources in paired batches')
    for path,rows in zip(paths,batches):
        report(mode,path,plan,rows)
    if len(batches)==2:
        print('| Module | Δ wall s | Δ CPU s | Δ body s | Δ peak B |')
        print('|---|---:|---:|---:|---:|')
        for n in plan:
            _,w,u,s,r,t = x[n]
            _,v,i,j,p,q = y[n]
            print(f'| {n} | {v-w} | {i+j-u-s} | {q-t} | {p-r} |')
