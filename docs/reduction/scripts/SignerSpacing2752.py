"""Count source-only spacing candidates. No Lean files are changed."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
SKIP = re.compile(r'^\s*(?:import|open|namespace|end|set_option|attribute|section|'
                  r'noncomputable section|syntax|notation|local notation|infix|'
                  r'macro|elab|example|scoped|local|export)\b|^\s*(?:#|@)')
ATOM = r'[A-Za-z0-9_ℕℤℚℝ]'
PAIR = re.compile(r"(?<=[A-Za-z0-9_ℕℤℚℝ')}\]]) (:=|:|=|→|∧|≤|≥|≠|↔|∈) (?=" + ATOM + ')')
COMMA = re.compile(r"(?<=[A-Za-z0-9_ℕℤℚℝ')}\]]), (?=" + ATOM + ')')
SIGNER = ('SignLog', 'UpperOffer', 'SignGate', 'SignHistory', 'SignRetry', 'SignReject',
          'LowerLeaf', 'SignReveal', 'SignInitial', 'SignRoute', 'SignLower', 'SignHT',
          'SignUpper', 'Top2752', 'HT3', 'SignOwner', 'OwnerMatched', 'SignLoop')


def count(src):
    """Skip whole lines crossing strings or comments. Do not join lines or arguments."""
    hits = Counter(files=1, source=len(src.encode()))
    depth = 0
    quoted = False
    for line in src.splitlines():
        skip = bool(depth or quoted)
        if skip or any(tag in line for tag in ('--', '/-', '"', '«', '‘', chr(96))):
            skip = True
            i = 0
            while i < len(line):
                token = line[i:i+2]
                if depth:
                    if token in ('/-', '-/'):
                        depth += (1 if token == '/-' else -1)
                        i += 2
                        continue
                elif quoted:
                    if line[i] == '\\':
                        i += 2
                        continue
                    if line[i] == '"':
                        quoted = False
                elif token == '--':
                    break
                elif token == '/-':
                    depth += 1
                    i += 2
                    continue
                elif line[i] == '"':
                    quoted = True
                i += 1
        if skip or SKIP.search(line):
            continue
        for symbol in PAIR.findall(line):
            hits[symbol] += 2
        hits[','] += len(COMMA.findall(line))
    if depth or quoted:
        return Counter(excluded=1)
    return hits


def report(name, c):
    base = c[':'] + c[':='] + c[',']
    other = sum(c[k] for k in ('≤','≥','≠','↔','∈'))
    total = base + other + c['='] + c['→'] + c['∧']
    print(name, 'files', c['files'], 'excluded', c['excluded'], 'bytes', c['source'],
          'colon', c[':'], 'assignment', c[':='], 'comma', c[','], 'base', base,
          'eq', c['='], 'arrow', c['→'], 'and', c['∧'], 'other', other, 'total', total)


def projection(folder):
    import hashlib
    folder = Path(folder)
    paths = [folder / x for x in ('sizes.tsv', 'redirects.tsv')]
    assert [hashlib.sha256(p.read_bytes()).hexdigest() for p in paths] == [
        '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13',
        'b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a']
    rows = [line.split('\t') for line in paths[0].read_text().splitlines()[1:]]
    all_names = {m for m, _, _ in rows}
    sizes = {m: int(n) for m, n, kind in rows if kind == 'src'}
    for row in paths[1].read_text().splitlines()[1:]:
        m, _, _, diff = row.split('\t')
        if m in sizes:
            sizes[m] -= int(diff)
    raw = subprocess.check_output(['git', 'ls-tree', '-l', 'cae8a714ff:src'], cwd=ROOT).decode()
    files = {}
    for line in raw.splitlines():
        meta, path = line.split('\t')
        m = path[:-5]
        if not path.endswith('.lean') or m not in sizes or int(meta.split()[3]) != sizes[m]:
            continue
        short = re.sub('^Uniform275[24]', '', m)
        if re.match('FinalP|ProductScalar|RimArithmetic|Ordinary|PairedLow|Outside|Transport|'
                    'ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|'
                    'Alias29Eval|Alias29Cached|Image', short):
            continue
        if re.search('Salt|Alias29Blocks|Alias29Sections|Image|Interior|Product|Early34|'
                     'Exact78|Fresh28|Nonce', m):
            continue
        if re.match('ShrinkTrim|Uniform2754(Final|.*Ledger|Remaining|Limited|ChainBins|Replay|Certified)', m):
            continue
        if m == 'SignLogCode2752' or m.startswith('HT3Launch'):
            continue
        files[m] = meta.split()[2]
    return files, all_names


def measure(files, kept, folder):
    import hashlib
    core, all_names = projection(folder)
    # Exclude complete boot and walk families containing the shared body candidates.
    extra = {m: files[m] for m in kept - all_names if m.startswith(SIGNER)
             and not m.startswith(('SignLogBoot', 'SignLogHT3', 'HT3Launch'))
             and 'Image' not in m and 'Code2752' not in m}
    groups = [Counter() for _ in range(3)]
    saved = [Counter() for _ in range(3)]
    digest = hashlib.sha256()
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
        for m, key in sorted({**core, **extra}.items()):
            reader.stdin.write((key + '\n').encode())
            reader.stdin.flush()
            sha, kind, size = reader.stdout.readline().split()
            if kind != b'blob' or sha.decode() != key:
                raise ValueError(m)
            src = reader.stdout.read(int(size)).decode()
            if reader.stdout.read(1) != b'\n':
                raise EOFError(m)
            group = 2 if m in extra else int(m.startswith('Sign'))
            hits = count(src)
            if group == 0:
                for key in (':', ':=', ','):
                    hits[key] = 0
            groups[group].update(hits)
            delta = sum(hits[key] for key in (':', ':=', ',', '=', '→', '∧', '≤', '≥', '≠', '↔', '∈'))
            saved[group][m] = delta
            digest.update(f'{group}\t{m}\t{sha.decode()}\t{delta}\n'.encode())
    for label, group in zip(('S-operators', 'S-signer', 'extra-signer'), groups):
        report(label, group)
    report('S', groups[0]+groups[1])
    for label, data in [('S', saved[0]+saved[1]), ('extra', saved[2])]:
        print(label, 'residual after 100,250,500 reversions',
              [sum(data.values()) - sum(v for _, v in data.most_common(k)) for k in (100, 250, 500)])
    print('counts digest', digest.hexdigest())

if __name__ == '__main__':
    folder = Path(sys.argv[1])
    paths = sorted(folder.rglob('*.lean'))
    if not paths:
        raise ValueError('supply a directory of submission sources')
    total = Counter()
    for path in paths:
        total.update(count(path.read_text()))
    report('submission', total)
