"""Score O and HC on three schedules. O routines adapted from ReaderOpen2752 at 4882cd10b."""
import contextlib,io,runpy
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def candidates(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(), delimiter='\t')
             if r['origin'] == 'src' and not re.search(
                 'FinalP|Interior|Salt|ShrinkTrim|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image|Nonce|Sign|FullLow|EBank|Eval|CachedRows|EndExact|FusionEarly|EndIntervalFresh|Step|Rad|Bank|'
                 'Reader|Transport|Product|SignLog|'
                 'FinalPProduct|SaltReader|Alias29Check|^Uniform2754(?:Load|Certified|Replay|Final|Ledger|HeaderLedger|PairedLowSix|TightLedger|RaisedLedger|Remaining|Limited|RetainedLedger|ChainBins)', r['module'])}
    tree = subprocess.check_output(['git', 'ls-tree', '-rl', '445934e31', 'src/'])
    for line in tree.splitlines():
        _, _, oid, length, name = line.split(maxsplit=4)
        m = name.decode()[4:-5]
        if sizes.get(m) == int(length):
            yield m, int(length), oid


def head(data):
    found = False
    depth = 0
    out = []
    for raw in data.splitlines(keepends=True):
        if depth or b'/-' in raw:
            depth += raw.count(b'/-')-raw.count(b'-/')
            if found or depth < 0:
                break
            continue
        if not found:
            if not raw.startswith(b'namespace '):
                continue
            found = True
        if not raw.strip():
            continue
        if not raw.startswith((b'namespace ', b'open ', b'set_option ', b'noncomputable section')):
            break
        if (b'--' in raw or b'/-' in raw or raw.count(b'(') != raw.count(b')')
                or raw.rstrip().endswith((b' in', b','))):
            break
        if raw.startswith(b'open ') and not re.fullmatch(rb'open [A-Za-z0-9_.() ]+\n', raw):
            break
        if raw.startswith(b'set_option ') and not re.fullmatch(rb'set_option [A-Za-z0-9_.]+ (?:true|false|[0-9]+)\n', raw):
            break
        out.append(raw)
    return tuple(out)


def source(path):
    with subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for m, n, oid in candidates(path):
            git.stdin.write(oid + b'\n')
            git.stdin.flush()
            assert git.stdout.readline().split() == [oid, b'blob', str(n).encode()]
            prefix = head(git.stdout.read(n))
            assert git.stdout.read(1) == b'\n'
            if prefix:
                yield prefix, m, n
        git.stdin.close()


def common(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def groups(rows, limit):
    value = [0]
    choices = []
    for i, (pre, _, _) in enumerate(rows):
        pick = value[-1], i, ()
        total = 0
        for j in range(i, max(-1, i-limit), -1):
            a, _, n = rows[j]
            total += n
            if total > 65536:
                break
            pre = common(pre, a)
            unit = sum(len(l) for l in pre if l.startswith((b'open ', b'set_option ')))
            gain = (i-j)*(unit-32)
            if value[j]+gain > pick[0]:
                pick = value[j]+gain, j, pre
        value.append(pick[0])
        choices.append(pick[1:])
    end = len(rows)
    while end:
        j, pre = choices[end-1]
        if j+1 < end:
            yield pre, [m for _, m, _ in rows[j:end]]
        end = j


def eligible(m):
    return not re.search('FinalP|Interior|Salt|ShrinkTrim|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image|Nonce|Sign|Product|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)',m)
def enclosed(x):
    if b'/-' in x or b'-/' in x:return False
    lines=[l for l in x.splitlines() if l.strip() and not l.startswith(b'--')]
    if lines.count(b'noncomputable section')!=1:return False
    i=lines.index(b'noncomputable section')
    if any(not l.startswith((b'import ',b'namespace ',b'open ',b'set_option ')) or l.endswith(b' in') for l in lines[:i]):return False
    closings=[b'end '+l[10:] for l in reversed(lines[:i]) if l.startswith(b'namespace ')]
    return lines[-1-len(closings):]==[b'end']+closings

def scopes(windows,scans):
    def outer(m):
        if m not in scans or re.search('FullLowDefs|(?:FinalPProductCell|ProductScalar)(?:(?:6|7|8)_16|(?:9|10|11|26)_32)(?![0-9])',m):return ()
        x=scans[m]
        if b'/-' in x or b'-/' in x:return ()
        lines=[l for l in x.splitlines() if l.strip() and not l.startswith((b'--',b'import '))]
        if not lines or not lines[0].startswith(b'namespace '):return ()
        name=lines[0][10:]
        if lines[-1]!=b'end '+name or b' ' in name or b'\t' in name:return ()
        return tuple(name.split(b'.'))
    prefixes={m:outer(m) for ms in windows for m in ms}
    c=Counter()
    for ms in windows:
        last=()
        for m in ms:
            path=prefixes[m]
            pre=common(path,last)
            if path:c['covered']+=1
            if pre:
                c['adjacent']+=1
                c['components']+=2*len(b'.'.join(pre))+2
                if len(pre)==len(path):
                    c['full']+=1
                    c['pairs']+=16+2*len(b'.'.join(path))
                if pre==path==last:c['identical']+=16+2*len(b'.'.join(path))
            last=path
    def price(paths,d):
        total=0
        i=0
        while i<len(paths):
            if len(paths[i])<=d:
                i+=1
                continue
            j=i+1
            prefix=paths[i]
            while j<len(paths) and len(paths[j])>d and paths[j][d]==paths[i][d]:
                prefix=common(prefix,paths[j])
                j+=1
            total+=16+2*len(b'.'.join(prefix[d:]))+price(paths[i:j],len(prefix))
            i=j
        return total
    raw=sum(16+2*len(b'.'.join(p)) for p in prefixes.values() if p)
    compact=sum(price([prefixes[m] for m in ms],0) for ms in windows)
    print(c,raw,compact,raw-compact)
    barrier=re.compile(r'FinalPProduct|ProductScalar|RimArithmetic|ChainRim|ShrinkTrim|Load|Alias29Check|Alias29Eval|Alias29Cached|Interior|Image|Salt|Sign')
    for pattern in (barrier,re.compile('FinalPProduct|ProductScalar|RimArithmetic|ShrinkTrim|Load')):
        reduced=[[prefixes[m] if not pattern.search(m) else () for m in ms] for ms in windows]
        before=sum(16+2*len(b'.'.join(p)) for part in reduced for p in part if p)
        print('omitting',pattern.pattern,before-sum(price(part,0) for part in reduced))
    return prefixes


def report(windows,lookup,scans):
    paths=scopes(windows,scans)
    n=g=0
    c=Counter()
    digest=sha256()
    for ms in windows:
        rows=[lookup.get(m,((),m,0)) for m in ms]
        units={m:[m] for m in ms}
        for pre,modules in groups(rows,5):
            repeats=len(modules)-1
            op,opt=(repeats*sum(len(l) for l in pre if l.startswith(cmd))
                    for cmd in (b'open ',b'set_option '))
            digest.update((' '.join([str(op),str(opt),*modules])+'\n').encode())
            c.update(groups=1,repeats=repeats,opens=op,options=opt,net=op+opt-32*repeats)
            units[modules[0]]=modules
            for m in modules[1:]:del units[m]
        run=0
        last=None
        for unit in list(units.values())+[[]]:
            key=paths[unit[0]] if unit else ()
            if not key or key!=last or not all(paths[m]==key and eligible(m) and enclosed(scans[m]) for m in unit):
                if run:
                    n+=run
                    g+=1
                    run=0
            if key and all(paths[m]==key and eligible(m) and enclosed(scans[m]) for m in unit):
                run+=len(unit)
            last=key
    print(len(windows),sum(map(len,windows)),c,digest.hexdigest())
    print('HC',n,g,26*(n-g),'combined',13*(n-g)+c['net']-97565)


def main(folder,launch,stress):
    hdr=runpy.run_path(str(Path(__file__).with_name('NonceHeaders2752.py')))
    with contextlib.redirect_stdout(io.StringIO()):
        hdr['main'](folder)
    lookup={m:(pre,m,n) for pre,m,n in source(folder/'sizes.tsv')}
    report([l.split()[1:] for l in (folder.parent/'window780.tsv').read_text().splitlines()],lookup,hdr['scans'])
    for p,d in [(launch,'c5e15e2cfb124c48e98a9154580d80c7a7b2de42c07e7414aadf2114e44c2e8a'),
                (stress,'f3b2688f94c8d3fecd8dc700fba2bffbf43aa721e8380ac3ad3507757e8b25ae')]:
        assert sha256(p.read_bytes()).hexdigest()==d
        with p.open() as f:
            report([row['members'].split() for row in csv.DictReader(f,delimiter='\t')
                    if row['group']=='S'],lookup,hdr['scans'])


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
