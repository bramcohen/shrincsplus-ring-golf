"""Generate unminified Pack41 development sources for the low16 tree.

Run from the repository root with Python 3.10 or later. Supply an empty
output directory and supplemental Lean source directories in queue order.
The default emits the 50-entry pilot. Pass --full for all entries.
"""
import argparse
import graphlib
import hashlib
import json
import re
from collections import defaultdict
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
EXTERNAL = {'Lean', 'ShrincsGolf', 'VCVio', 'Init', 'Mathlib', 'Std'}
HEADER = re.compile(rb'(?m)^[ \t]*import +([^\n]*)\n?')
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»'.encode())
COMMENT = re.compile(rb'/-|-/')
DECL = re.compile(
    r'^(?:(?:noncomputable|private|protected|unsafe|partial|scoped|local|nonrec|meta|public)\s+)*'
    r'(def|theorem|lemma|abbrev|opaque|class|structure|inductive|axiom|instance)\s+([^\s({:\[⦃]+)?')
PARSER = re.compile(r'^(?:(?:local|scoped) )?(?:syntax|macro|elab|notation|infix\w*|prefix|postfix|initialize)\b')


def read_sources(dirs):
    todo = ROOTS.copy()
    bodies, imports = {}, {}
    while todo:
        name = todo.pop()
        if name in bodies or name.split('.')[0] in EXTERNAL:
            continue
        path = Path('src', name.replace('.', '/') + '.lean')
        if not path.is_file():
            path = next((d / (name + '.lean') for d in dirs if (d / (name + '.lean')).is_file()), None)
        if not path:
            raise FileNotFoundError(name)
        src = path.read_bytes().replace(b'\r\n', b'\n').replace(b'\r', b'\n')
        # These three modules use binders containing the scanner term
        # "extern". Rename only their local variables, preserving comments.
        if name in {'PrepaidD', 'CreditAudit', 'History'}:
            def rename(match):
                return {b'external': b'hAliasCharge',
                        b'externalMass': b'aliasChargeMass'}.get(match[0], match[0])
            src = re.sub(rb'--[^\n]*|\bexternal(?:Mass)?\b', rename, src)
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


def make_plan(bodies, imports):
    deps = {m: set(ds).intersection(bodies) for m, ds in imports.items()}
    profiles, ends, owner, slot = {}, {}, {}, {}
    bins = defaultdict(list)
    groups, sizes, occupied = [], [], []
    isolated = set()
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
        start = max((slot[d] for d in deps[m] if d not in isolated and profiles[d] == key), default=0)
        for k in range(start, len(candidates)):
            g = candidates[k]
            if (sizes[g] + size <= 5000000 and len(groups[g]) < 64 and
                    occupied[g].isdisjoint(names)):
                break
        else:
            k, g = len(candidates), len(groups)
            candidates.append(g)
            groups.append([])
            sizes.append(0)
            occupied.append(set())
        owner[m], slot[m] = g, k
        groups[g].append(m)
        sizes[g] += size
        occupied[g].update(names)
    graph = {i: {owner[d] for m in group for d in deps[m]} - {i}
             for i, group in enumerate(groups)}
    return [groups[i] for i in ordered(graph)], ends


def entry(i):
    return f'ReaderPack41E{i:03d}'


def emit(out, groups, ends, bodies, imports, full):
    owner = {m: i for i, group in enumerate(groups) for m in group}
    todo = list(range(len(groups))) if full else [519]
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
    args = parser.parse_args()
    if args.report_probes and not args.full:
        parser.error('--report-probes requires --full')
    bodies, imports = read_sources(args.sources)
    groups, ends = make_plan(bodies, imports)
    index = emit(args.output, groups, ends, bodies, imports, args.full)
    if args.report_probes:
        report_probes(index, args.report_probes)
    if args.index:
        args.index.write_text(json.dumps(index, indent=2) + '\n')


if __name__ == '__main__':
    main()
