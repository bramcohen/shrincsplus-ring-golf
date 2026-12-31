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


ALIASES = {
    'RiscvZkvm.Rv64.MachineState': 'mS7',
    'RiscvZkvm.Rv64.MachineState.getMem': 'mM7',
    'RiscvZkvm.Rv64.MachineState.getReg': 'mR7',
    'BitVec.ofNat': 'bN7',
    'BitVec.toNat_ofNat': 'bT7',
    'BitVec.eq_of_toNat_eq': 'bE7',
    'BitVec.zeroExtend': 'bZ7',
    'Nat.mod_eq_of_lt': 'nM7',
    'Nat.add_comm': 'nC7',
    'Nat.add_assoc': 'nA7',
    'Fintype.card': 'fC7',
    'Finset.mem_univ': 'fU7',
    'Finset.sum_le_sum': 'fL7',
    'Finset.sum_congr': 'fS7',
    'Finset.mem_filter': 'fF7',
    'List.mem_cons': 'lC7',
    'List.length_append': 'lA7',
    'List.length_cons': 'lN7',
    'List.append_assoc': 'lS7',
}
TOKENS = {name: name for name in ALIASES}
for name in ALIASES:
    if name.startswith('RiscvZkvm.Rv64.'):
        TOKENS[name.removeprefix('RiscvZkvm.Rv64.')] = name
DIRECT = re.compile(r"(?<![\w'.])(" + '|'.join(re.escape(k) for k in TOKENS) + r")(?![\w'.])")
FIELD = re.compile(r"(?<![\w'.])([a-z][0-9]?)[.](getReg|getMem)(?= )")


def uses(line):
    for found in DIRECT.finditer(line):
        key = TOKENS[found[1]]
        yield key, len(found[1]) - len(ALIASES[key])
    for found in FIELD.finditer(line):
        key = 'RiscvZkvm.Rv64.MachineState.' + found[2]
        yield key, len(found[2]) - len(ALIASES[key])


def price_aliases(data, windows):
    import hashlib
    if hashlib.sha256(windows.read_bytes()).hexdigest() != (
            '6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'):
        raise ValueError('window order changed')
    bundles = {m: group for group, row in
               (line.split('\t') for line in windows.read_text().splitlines())
               for m in row.split()}
    for label, group in [('S', True), ('supplier', False)]:
        costs = Counter()
        for m, hits in data.items():
            if (m in bundles) != group:
                continue
            for name in ALIASES:
                costs[bundles.get(m, m), name] += hits[name]
        net = Counter()
        commands = 0
        for (_, name), saving in costs.items():
            scope, decl = name.rsplit('.', 1)
            command = f'open {scope} renaming {decl} → {ALIASES[name]}\n'
            residual = saving - len(command.encode())
            if residual > 0:
                net[name] += residual
                commands += 1
        print(label, 'commands', commands, 'net', sum(net.values()), 'half', sum(net.values())//2,
              'fields', sum(net[k] for k in ALIASES if k.endswith(('.getMem', '.getReg'))))
        print(net.most_common(6))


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
        for key, delta in uses(line):
            hits[key] += delta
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
    names = {}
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
            names[m] = hits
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
    if '--aliases' in sys.argv:
        price_aliases(names, Path(sys.argv[sys.argv.index('--aliases') + 1]))

if __name__ == '__main__':
    folder = Path(sys.argv[1])
    paths = sorted(folder.rglob('*.lean'))
    if not paths:
        raise ValueError('supply a directory of submission sources')
    total = Counter()
    for path in paths:
        total.update(count(path.read_text()))
    report('submission', total)
