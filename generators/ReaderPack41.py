"""Generate unminified Pack41 development sources for the low21 tree.

Run from the repository root with Python 3.10 or later. Supply an empty
output directory and supplemental Lean source directories in queue order.
Omit source directories for the self-contained 50-entry archive pilot. Pass --full for all entries.
"""
import argparse
import csv
import graphlib
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOTS = """
ProductScalar11_16Cuts2752
ProductScalar12_16Cuts2752
ProductScalar13_32Cuts2752
ProductScalar14_32Cuts2752
ProductScalar16_16Cuts2752
ProductScalar17_16Cuts2752
ProductScalar18_32Cuts2752
ProductScalar19_32Cuts2752
ProductScalar21_16Cuts2752
ProductScalar22_16Cuts2752
ProductScalar23_32Cuts2752
ProductScalar24_32Cuts2752
ProductScalar26_16Cuts2752
ProductScalar27_16Cuts2752
ProductScalar8_16Cuts2752
ProductScalar9_32Cuts2752
SecurityBands2752
SecurityClose2752
Uniform2752FinalPProductScalarAllV2
Uniform2752FinalPTopsFixed
Uniform2752FinalPTopsFixedUA
Uniform2752FinalPTopsMask
Uniform2752HeavyBillParts
Uniform2752ReaderLogPrice
Uniform2752ReaderLogRecord
Uniform2752SecurityInputs
Uniform2752SecurityInputsBands
Uniform2752TopInputsComposed
Uniform2754ChainBinsPlane0
Uniform2754ChainBinsPlane1
Uniform2754ChainBinsPlane2
Uniform2754ChainBinsPlane3
Uniform2754ChainBinsPlane4
Uniform2754ChainBinsPlane5
Uniform2754SmallAll
Uniform2754SmallReplay0
Uniform2754SmallReplay1
Uniform2754SmallReplay2
Uniform2754SmallReplay3
Uniform2754SmallReplay4
Uniform2754SmallReplay5
""".split()
# The maximal original modules in the 50-entry pilot. All are tracked.
PILOT_ROOTS = """
Alias29BiPack
Alias29CDF
Alias29ContactsPairMatrix
Alias29Convolve
Alias29Distinct
Alias29FieldOps
Alias29Tree
Alias29Wire
ExtractWindow
FaceWide
FiveColumns
FlowLocal
FlowMap
HighScaled
HonestAbsoluteRetry
MomentBound
PrefixRecord
PrefixUnion
PulseFacts
RootEarlyCondition
RootFitsStages
RootPrefixSplit
SiblingPool
Uniform2752CoupledExchange
Uniform2752PlayerPathCount
Uniform2752QuietFeeMono
Uniform2752SpillTail
Uniform2754CallsAccess
Uniform2754CallsGather
Uniform2754CallsRows
Uniform2754HighSourceTable
Uniform2754RetryFrames
""".split()
PILOT_IDS = (
    1, 13, 16, 17, 23, 63, 69, 106, 107, 108, 110, 111, 146, 147, 150, 181,
    182, 215, 216, 247, 268, 286, 299, 360, 361, 372, 379, 380, 387, 388,
    389, 396, 402, 412, 422, 431, 439, 452, 464, 465, 466, 477, 483, 484,
    492, 493, 500, 509, 510, 519,
)
PILOT_SHA256 = 'af08294ccebc1ac4ecd6e8d82e4ad736d94851aaa6909ebc132f4ebcfa5536d1'
EXTERNAL = {'Lean', 'ShrincsGolf', 'VCVio', 'Init', 'Mathlib', 'Std'}
HEADER = re.compile(rb'(?m)^[ \t]*import +([^\n]*)\n?')
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»'.encode())
COMMENT = re.compile(rb'/-|-/')
DECL = re.compile(
    r'^(?:(?:noncomputable|private|protected|unsafe|partial|scoped|local|nonrec|meta|public)\s+)*'
    r'(def|theorem|lemma|abbrev|opaque|class|structure|inductive|axiom|instance)\s+([^\s({:\[⦃]+)?')
PARSER = re.compile(r'^(?:(?:local|scoped) )?(?:syntax|macro|elab|notation|infix\w*|prefix|postfix|initialize)\b')


def read_sources(dirs, roots, export=None, hashes=None):
    if export:
        export.mkdir(parents=True, exist_ok=False)
    todo = roots.copy()
    bodies, imports = {}, {}
    while todo:
        name = todo.pop()
        if name in bodies or name.split('.')[0] in EXTERNAL:
            continue
        path = Path('src', name.replace('.', '/') + '.lean')
        supplemental = not path.is_file()
        if supplemental:
            path = next((d / (name + '.lean') for d in dirs if (d / (name + '.lean')).is_file()), None)
        if not path:
            raise FileNotFoundError(name)
        raw = path.read_bytes()
        if supplemental and export:
            (export / (name + '.lean')).write_bytes(raw)
        src = raw.replace(b'\r\n', b'\n').replace(b'\r', b'\n')
        # These three modules use binders containing the scanner term
        # "extern". Rename only their local variables, preserving comments.
        if name in {'PrepaidD', 'CreditAudit', 'History'}:
            def rename(match):
                return {b'external': b'hAliasCharge',
                        b'externalMass': b'aliasChargeMass'}.get(match[0], match[0])
            src = re.sub(rb'--[^\n]*|\bexternal(?:Mass)?\b', rename, src)
        if hashes is not None:
            hashes[name] = hashlib.sha256(src).hexdigest()
        deps = [v.split(b'--', 1)[0].decode().strip() for v in HEADER.findall(src)]
        if any(not re.fullmatch(r"[\w.']+", v) for v in deps):
            raise ValueError(name)
        imports[name] = deps
        bodies[name] = HEADER.sub(b'', src)
        todo.extend(deps)
    return bodies, imports


def commands(src):
    """Mask nested comments and strings for line classification, never output."""
    pos = depth = 0
    parts = []
    while match := (COMMENT if depth else TOKENS).search(src, pos):
        token = match[0]
        if not depth:
            parts.append(src[pos:match.start()])
            parts.append(token if token.startswith('«'.encode()) else b' ')
        else:
            parts.append(b'\n' * src[pos:match.start()].count(b'\n'))
        if token == b'/-':
            depth += 1
        elif depth and token == b'-/':
            depth -= 1
        pos = match.end()
    if depth:
        raise ValueError('Unclosed comment')
    parts.append(src[pos:])
    return b''.join(parts).splitlines()


def profile(module, src):
    stack, names = [], set()
    effect = parser = local = False
    for line in commands(src):
        if not line or line[0] in b'0123456789,[](){}#|':
            continue
        text = line[:1024].decode(errors='replace').strip()
        if text.split(None, 1)[:1] == ['deriving']:
            effect = True
        if line[0] in b' \t' and not re.match(
                r'(?:private |namespace |section\b|end\b|open |set_option |attribute |local |scoped |variable |instance |@\[)', text):
            continue
        while text.startswith('@[') and ']' in text:
            attr, _, text = text.partition(']')
            effect |= 'local ' not in attr
            text = text.strip()
        if not text:
            continue
        key, *args = text.split()
        if key in ('section', 'namespace') or text.startswith('noncomputable section'):
            if key == 'noncomputable':
                key, args = 'section', args[1:]
            for part in args[0].split('.') if args else ['']:
                stack.append((key, part))
            continue
        if key == 'end':
            close = args[0].split('.') if args else ['']
            if len(stack) < len(close) or (args and [v for _, v in stack[-len(close):]] != close):
                raise ValueError((module, text, stack))
            del stack[-len(close):]
            continue
        local |= key == 'local'
        parser |= bool(PARSER.match(text))
        effect |= key in ('macro', 'elab', 'scoped', 'deriving', 'export', 'initialize',
                          'syntax', 'notation', 'infix', 'prefix', 'postfix')
        effect |= key == 'attribute' and 'local ' not in text
        if match := DECL.match(text):
            kind, name = match.groups()
            if kind == 'instance':
                effect |= 'local ' not in text[:match.start(1)]
                if name in ('where', 'in'):
                    continue
            if name:
                ns = [v for tag, v in stack if tag == 'namespace']
                names.add(name[7:] if name.startswith('_root_.') else '.'.join(ns + [name]))
    effect |= parser and not local
    end = ''.join('end' + (' ' + v if v else '') + '\n' for _, v in reversed(stack))
    return names, effect, effect and parser, end.encode()


def ordered(graph):
    return list(graphlib.TopologicalSorter({m: sorted(graph[m]) for m in sorted(graph)}).static_order())


GIB = 1 << 30
CHECK = re.compile(
    r'(Uniform2754PairedLow)(WidthRun[0-9]+B[0-9]+|Q6S6|Q6Prefix)'
    r'(?:Rows[0-9]+To[0-9]+Check|Bound(?:16|32|64)Check)2752')


def split_parent(name):
    match = CHECK.fullmatch(name)
    if not match:
        return None
    prefix, tag = match.groups()
    return prefix + tag + ('Closed2752' if tag.startswith('Width') else '')


def measurements(path):
    peaks = {}
    with path.open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            key = row['module'], row['sha256']
            value = int(row['peak_B'])
            if value <= 0 or not re.fullmatch('[a-f0-9]{64}', key[1]):
                raise ValueError(key)
            peaks[key] = max(peaks.get(key, 0), value)
    return peaks


def forecast(path, index, hashes, peaks, allowance):
    # Measured bytes refer only to this exact member source. A historical
    # parent peak controls placement but is not a measurement of its children.
    with path.open('w') as out:
        writer = csv.writer(out, delimiter='\t', lineterminator='\n')
        writer.writerow(['entry', 'members', 'observed', 'unmeasured', 'max_observed_B',
                         'largest_member', 'member_screen_B', 'merge_B', 'forecast_B'])
        for e, members in index.items():
            known = [(peaks[m, hashes[m]], m) for m in members if (m, hashes[m]) in peaks]
            missing = len(members) - len(known)
            peak, member = max(known, default=(0, ''))
            screen = max(peak, 10 * GIB if missing else 0)
            merge = allowance if len(members) > 1 else 0
            writer.writerow([e, len(members), len(known), missing, peak, member,
                             screen, merge, screen + merge])


def make_plan(bodies, imports, *, parents=None, solo=(), cap=1):
    deps = {m: set(ds).intersection(bodies) for m, ds in imports.items()}
    profiles, ends, owner, slot = {}, {}, {}, {}
    bins = defaultdict(list)
    groups, sizes, occupied = [], [], []
    isolated = set()
    parts, sealed = [], set()
    parents = parents or {}
    for m in ordered(deps):
        names, effect, separate, ends[m] = profile(m, bodies[m])
        effects = {m} if effect else set()
        external = set(imports[m]) - deps[m]
        for d in deps[m]:
            effects.update(profiles[d][0])
            external.update(profiles[d][1])
        key = profiles[m] = frozenset(effects), frozenset(external)
        if separate:
            isolated.add(m)
        size = len(bodies[m]) + 13 + len(ends[m])
        candidates = [] if separate else bins[key]
        parent = parents.get(m)
        start = max((slot[d] for d in deps[m] if d not in isolated and profiles[d] == key), default=0)
        for k in range(start, len(candidates)):
            g = candidates[k]
            if m in solo or g in sealed or (parent and parts[g][parent] >= cap):
                continue
            if (sizes[g] + size <= 5000000 and len(groups[g]) < 64 and
                    occupied[g].isdisjoint(names)):
                break
        else:
            k, g = len(candidates), len(groups)
            candidates.append(g)
            groups.append([])
            sizes.append(0)
            occupied.append(set())
            parts.append(Counter())
        if m in solo:
            sealed.add(g)
        if parent:
            parts[g][parent] += 1
        owner[m], slot[m] = g, k
        groups[g].append(m)
        sizes[g] += size
        occupied[g].update(names)
    graph = {i: {owner[d] for m in group for d in deps[m]} - {i}
             for i, group in enumerate(groups)}
    return [groups[i] for i in ordered(graph)], ends


def pilot_groups(plan):
    """Recover the original numbering and one tie from the full order."""
    groups = dict(zip(PILOT_IDS, plan, strict=True))
    group = groups[13]
    first = group.index('Uniform2752PlayerPathCount')
    second = group.index('Uniform2752SpillTail')
    if first < second:
        group[first], group[second] = group[second], group[first]
    return groups


def entry(i):
    return f'ReaderPack41E{i:03d}'


def emit(out, groups, ends, bodies, imports, full):
    owner = {m: i for i, group in groups.items() for m in group}
    todo = list(groups) if full else [519]
    selected = set()
    while todo:
        i = todo.pop()
        if i in selected:
            continue
        selected.add(i)
        todo.extend(owner[d] for m in groups[i] for d in imports[m] if d in owner)
    if not full and len(selected) != 50:
        raise ValueError('Pilot membership changed')
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('Use an empty output directory')
    digest = hashlib.sha256()
    index = {}
    for i in sorted(selected):
        group = groups[i]
        header = dict.fromkeys(entry(owner[d]) if d in owner else d
                               for m in group for d in imports[m] if owner.get(d) != i)
        parts = [('import ' + d + '\n').encode() for d in header]
        for m in group[:-1]:
            parts.extend([b'section\n', bodies[m], b'\n', ends[m], b'end\n'])
        parts.append(bodies[group[-1]])
        data = b''.join(parts)
        if len(data) > 8388608:
            raise ValueError(entry(i))
        filename = entry(i) + '.lean'
        (out / filename).write_bytes(data)
        digest.update((hashlib.sha256(data).hexdigest() + '  ' + filename + '\n').encode())
        index[entry(i)] = group
    if not full and digest.hexdigest() != PILOT_SHA256:
        raise ValueError('Generated pilot differs from the recorded digest')
    print(len(selected), sum(map(len, index.values())), digest.hexdigest())
    print(' '.join(dict.fromkeys(entry(owner[r]) for r in ROOTS)) if full else entry(519))
    return index


def report_probes(index, directory):
    """Write separate queue probes. Never mix the two declaration sets."""
    owner = {m: name for name, members in index.items() for m in members}
    names = ('complete', 'low_bill', 'low_bill_of_ticks', 'security')
    reports = ''.join(f'#print axioms Alias29.U2752.images2752_{n}\n' for n in names)
    directory.mkdir(parents=True, exist_ok=False)
    for mode, roots in [('Original', ROOTS), ('Packed', dict.fromkeys(owner[r] for r in ROOTS))]:
        probe = directory / f'ReaderPack41{mode}Reports.lean'
        data = (''.join(f'import {m}\n' for m in roots) + reports).encode()
        probe.write_bytes(data)
        print(probe.name, hashlib.sha256(data).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('sources', type=Path, nargs='*')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--index', type=Path)
    parser.add_argument('--report-probes', type=Path)
    parser.add_argument('--export-extra', type=Path)
    parser.add_argument('--peaks', type=Path, help='TSV with module, sha256, peak_B')
    parser.add_argument('--forecast', type=Path)
    parser.add_argument('--merge-bytes', type=int, default=4 * GIB,
                        help='allowance per merged entry in bytes (provisional default 4 GiB)')
    parser.add_argument('--parts-per-entry', type=int, help='limit sibling checks per high parent')
    parser.add_argument('--solo-bounds', action='store_true', help='isolate high-parent scalar bounds')
    parser.add_argument('--solo-checks', action='store_true', help='isolate every high-parent check')
    parser.add_argument('--solo-high', action='store_true', help='isolate exact high-peak members')
    args = parser.parse_args()
    limits = args.parts_per_entry is not None or args.solo_checks or args.solo_high or args.solo_bounds
    if limits and not (args.full and args.peaks):
        parser.error('boundary controls require --full and --peaks')
    if args.parts_per_entry is not None and args.parts_per_entry < 1:
        parser.error('sibling cap must be positive')
    if args.merge_bytes < 0:
        parser.error('specify nonnegative --merge-bytes for --forecast')
    if args.report_probes and not args.full:
        parser.error('--report-probes requires --full')
    archive = not args.full
    if args.export_extra and archive:
        parser.error('--export-extra requires --full')
    hashes = {}
    bodies, imports = read_sources(args.sources, PILOT_ROOTS if archive else ROOTS,
                                   args.export_extra, hashes)
    peaks = measurements(args.peaks) if args.peaks else {}
    high = {m for (m, _), peak in peaks.items() if peak > 11 * GIB}
    siblings = {m: split_parent(m) for m in bodies if split_parent(m) in high}
    solo = set(siblings) if args.solo_checks else set()
    if args.solo_bounds:
        solo.update(m for m in siblings if 'Bound' in m)
    if args.solo_high:
        solo.update(m for m in bodies if peaks.get((m, hashes[m]), 0) > 11 * GIB)
    parents = siblings if args.parts_per_entry else {}
    plan, ends = make_plan(bodies, imports, parents=parents, solo=solo,
                           cap=args.parts_per_entry or 1)
    groups = pilot_groups(plan) if archive else dict(enumerate(plan))
    index = emit(args.output, groups, ends, bodies, imports, args.full)
    if args.forecast:
        forecast(args.forecast, index, hashes, peaks, args.merge_bytes)
    if args.report_probes:
        report_probes(index, args.report_probes)
    if args.index:
        args.index.write_text(json.dumps(index, indent=2) + '\n')


if __name__ == '__main__':
    main()
