"""Generate unminified Pack41 development sources for the low21 tree.

Run from the repository root with Python 3.10 or later. Supply an empty
output directory (or --dry-run) and supplemental Lean source directories in
queue order. Omit source directories for the self-contained 50-entry archive
pilot. Pass --full for all entries.

PackingPlan2752 options:
- --coarse-ext: package-stratum external-key coarsening (Rule 2).
- --mode {s1,s2}: s1 emits `set_option Elab.async false` (local/CI safe);
  s2 additionally emits `set_option debug.skipKernelTC true` and requires
  --venue (never emitted in local or CI builds).
- Memory co-scheduling closure: adds minimal topological mutex imports so no
  two incomparable packs can co-run if the sum of their estimated peaks
  exceeds 24 GiB minus a 2 GiB reserve (22 GiB), using the 7.5 GiB upper
  ordinary RSS figure and serializing all >10.5 GiB singletons.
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
EXTERNAL = {'Lean', 'ShrincsGolf', 'VCVio', 'Init', 'Mathlib', 'Std', 'RiscvZkvm'}
HISTORICAL_STRESS_SOLO = frozenset({
    'Uniform2754PairedHighStep9',
    'Uniform2754PairedHighStepU64',
    'Alias29Check28B',
    'Alias29Check28C',
    'Alias29Check28D',
    'Alias29Check28E',
    'Alias29Check10B',
    'Alias29Check15B',
})
HEADER = re.compile(rb'(?m)^[ \t]*import +([^\n]*)\n?')
TOKENS = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»'.encode())
COMMENT = re.compile(rb'/-|-/')
DECL = re.compile(
    r'^(?:(?:noncomputable|private|protected|unsafe|partial|scoped|local|nonrec|meta|public)\s+)*'
    r'(def|theorem|lemma|abbrev|opaque|class|structure|inductive|axiom|instance)\s+([^\s({:\[⦃]+)?')
PARSER = re.compile(r'^(?:(?:local|scoped) )?(?:syntax|macro|elab|notation|infix\w*|prefix|postfix|initialize)\b')

GIB = 1 << 30
CGROUP_LIMIT_B = 24 * GIB
RESERVE_B = 2 * GIB
CO_RUN_LIMIT_B = CGROUP_LIMIT_B - RESERVE_B  # 22 GiB
ORDINARY_PEAK_B = int(7.5 * GIB)             # PackingPlan2752 upper ordinary RSS (7.5 GiB, not 6.5)
MUTEX_THRESHOLD_B = int(10.5 * GIB)          # Serialize all >10.5 GiB singletons


def mode_option_lines(mode, venue):
    """Return file/section option lines. Mode S2 is permitted ONLY when venue=True."""
    if mode == 's2':
        if not venue:
            raise ValueError('Mode S2 (debug.skipKernelTC true) is only allowed with --venue')
        return [b'set_option Elab.async false\n', b'set_option debug.skipKernelTC true\n']
    if mode == 's1':
        return [b'set_option Elab.async false\n']
    if mode == 'none':
        return []
    raise ValueError(f'Unknown mode: {mode}')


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


def profile(module, src, *, no_instance_split=False):
    stack, names = [], set()
    effect = parser = local = False
    for line in commands(src):
        if not line or line[0] in b'0123456789,[](){}#|':
            continue
        text = line[:1024].decode(errors='replace').strip()
        if not no_instance_split and text.split(None, 1)[:1] == ['deriving']:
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
        effect_keys = ('macro', 'elab', 'scoped', 'export', 'initialize',
                       'syntax', 'notation', 'infix', 'prefix', 'postfix')
        if not no_instance_split:
            effect_keys = effect_keys + ('deriving',)
        effect |= key in effect_keys
        effect |= key == 'attribute' and 'local ' not in text
        if match := DECL.match(text):
            kind, name = match.groups()
            if kind == 'instance':
                if not no_instance_split:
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


def make_plan(bodies, imports, *, parents=None, solo=(), cap=1,
              coarse_ext=False, option_bytes=0, no_instance_split=False):
    deps = {m: set(ds).intersection(bodies) for m, ds in imports.items()}
    profiles, ends, owner, slot = {}, {}, {}, {}
    anc_all, anc_strict = {}, {}
    bins = defaultdict(list)
    groups, sizes, occupied = [], [], []
    isolated = set()
    parts, sealed = [], set()
    parents = parents or {}
    solo_set = set(solo)
    for m in ordered(deps):
        names, effect, separate, ends[m] = profile(
            m, bodies[m], no_instance_split=no_instance_split)
        effects = {m} if effect else set()
        raw_ext = set(imports[m]) - deps[m]
        external = {d.split('.')[0] for d in raw_ext} if coarse_ext else set(raw_ext)
        for d in deps[m]:
            effects.update(profiles[d][0])
            external.update(profiles[d][1])
        key = profiles[m] = frozenset(effects), frozenset(external)
        is_solo = separate or (m in solo_set)
        if separate:
            isolated.add(m)
        # Propagate transitive ancestor slot bounds across ALL predecessors
        # (including isolated singletons) so DAG cycles are impossible.
        a_all, a_strict = {}, {}
        for d in deps[m]:
            for k2, s2 in anc_all[d].items():
                if s2 > a_all.get(k2, -1):
                    a_all[k2] = s2
            for k2, s2 in anc_strict[d].items():
                if s2 > a_strict.get(k2, -1):
                    a_strict[k2] = s2
            if d not in isolated:
                dk, ds = profiles[d], slot[d]
                if ds > a_all.get(dk, -1):
                    a_all[dk] = ds
                if dk != key:
                    for k2, s2 in anc_all[d].items():
                        if s2 > a_strict.get(k2, -1):
                            a_strict[k2] = s2
                    if ds > a_strict.get(dk, -1):
                        a_strict[dk] = ds
            else:
                for k2, s2 in anc_all[d].items():
                    if s2 > a_strict.get(k2, -1):
                        a_strict[k2] = s2
        anc_all[m] = a_all
        anc_strict[m] = a_strict

        size = len(bodies[m]) + 13 + len(ends[m]) + option_bytes
        candidates = [] if separate else bins[key]
        parent = parents.get(m)
        same_dep_max = max((slot[d] for d in deps[m] if d not in isolated and profiles[d] == key),
                           default=0)
        strict_min = a_strict.get(key, -1) + 1
        start = max(same_dep_max, strict_min)
        for k in range(start, len(candidates)):
            g = candidates[k]
            if is_solo or g in sealed or (parent and parts[g][parent] >= cap):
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
        if is_solo:
            sealed.add(g)
            isolated.add(m)
        if parent:
            parts[g][parent] += 1
        owner[m], slot[m] = g, k
        groups[g].append(m)
        sizes[g] += size
        occupied[g].update(names)
    graph = {i: {owner[d] for m in group for d in deps[m]} - {i}
             for i, group in enumerate(groups)}
    return [groups[i] for i in ordered(graph)], ends


def pack_uses_mathlib(groups, imports):
    """Return dict pack_id -> bool indicating transitive Mathlib import."""
    owner = {m: i for i, group in groups.items() for m in group}
    direct = {
        i: any(d == 'Mathlib' or d.startswith('Mathlib.')
               for m in group for d in imports[m])
        for i, group in groups.items()
    }
    graph = {
        i: {owner[d] for m in group for d in imports[m] if d in owner} - {i}
        for i, group in groups.items()
    }
    uses = {}
    for i in ordered(graph):
        uses[i] = direct[i] or any(uses[d] for d in graph[i])
    return uses


def compute_mutex_edges(groups, selected, imports, hashes, peaks, *,
                        ordinary_peak_B=ORDINARY_PEAK_B,
                        co_run_limit_B=CO_RUN_LIMIT_B,
                        mutex_threshold_B=MUTEX_THRESHOLD_B):
    """Compute minimal topological mutex import edges closing the co-scheduling hole.

    Guarantees that for every pair of incomparable packs (i, j) in the final DAG:
      1. est_peak[i] + est_peak[j] <= co_run_limit_B (24 GiB - 2 GiB reserve = 22 GiB);
      2. NOT (est_peak[i] > mutex_threshold_B and est_peak[j] > mutex_threshold_B).
    """
    sel = set(selected)
    owner = {m: i for i in sel for m in groups[i]}
    base_deps = {
        i: {owner[d] for m in groups[i] for d in imports[m] if d in owner} - {i}
        for i in sel
    }
    topo = ordered(base_deps)
    pos = {i: idx for idx, i in enumerate(topo)}
    n = len(topo)

    # Estimated peak per pack: at least ordinary_peak_B (7.5 GiB upper RSS),
    # or the max measured member peak if higher.
    est_peak = {}
    for i in topo:
        measured = [peaks[m, hashes[m]] for m in groups[i] if (m, hashes[m]) in peaks]
        est_peak[i] = max([ordinary_peak_B] + measured)

    def build_anc(deps_map):
        anc = [0] * n
        for idx, u in enumerate(topo):
            mask = 0
            for d in deps_map[u]:
                di = pos[d]
                mask |= anc[di] | (1 << di)
            anc[idx] = mask
        return anc

    deps_map = {i: set(base_deps[i]) for i in topo}
    mutex_edges = {i: [] for i in topo}

    # 1. Serialize all >10.5 GiB singletons/packs in strict topological order.
    heavy = [i for i in topo if est_peak[i] > mutex_threshold_B]
    anc = build_anc(deps_map)
    for a, b in zip(heavy, heavy[1:]):
        ai, bi = pos[a], pos[b]
        if not ((anc[bi] >> ai) & 1):
            deps_map[b].add(a)
            mutex_edges[b].append(a)
            anc = build_anc(deps_map)

    # 2. Close the general co-scheduling hole: no two incomparable packs may
    #    have est_peak[a] + est_peak[b] > co_run_limit_B (22 GiB).
    for bi in range(n):
        b = topo[bi]
        pb = est_peak[b]
        if pb + ordinary_peak_B <= co_run_limit_B:
            # Can only exceed co_run_limit_B with a pack whose peak > co_run_limit_B - pb.
            pass
        changed = False
        for ai in range(bi - 1, -1, -1):
            a = topo[ai]
            if est_peak[a] + pb > co_run_limit_B and not ((anc[bi] >> ai) & 1):
                deps_map[b].add(a)
                mutex_edges[b].append(a)
                anc[bi] |= anc[ai] | (1 << ai)
                changed = True
        if changed:
            anc = build_anc(deps_map)

    # 3. Verify both co-scheduling invariants and compute max incomparable pair sum.
    max_corun_B = max((est_peak[i] for i in topo), default=0)
    for ai in range(n):
        a = topo[ai]
        pa = est_peak[a]
        for bi in range(ai + 1, n):
            b = topo[bi]
            if not ((anc[bi] >> ai) & 1):
                pb = est_peak[b]
                if pa + pb > co_run_limit_B:
                    raise AssertionError(f'Co-scheduling violation: {a} ({pa}) + {b} ({pb}) > {co_run_limit_B}')
                if pa > mutex_threshold_B and pb > mutex_threshold_B:
                    raise AssertionError(f'Heavy singleton co-run: {a} ({pa}) and {b} ({pb})')
                if pa + pb > max_corun_B:
                    max_corun_B = pa + pb

    return mutex_edges, est_peak, max_corun_B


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


def select_entries(groups, imports, full, use_pilot_ids):
    owner = {m: i for i, group in groups.items() for m in group}
    todo = list(groups) if (full or not use_pilot_ids) else [519]
    selected = set()
    while todo:
        i = todo.pop()
        if i in selected:
            continue
        selected.add(i)
        todo.extend(owner[d] for m in groups[i] for d in imports[m] if d in owner)
    return selected


def _split_coalesce_header(sec_bytes: bytes):
    lines = sec_bytes.splitlines(keepends=True)
    hdr, ns_names = [], []
    idx = 0
    while idx < len(lines):
        ln = lines[idx]
        if ln.startswith(b'namespace '):
            hdr.append(ln)
            ns_names.append(ln[len(b'namespace '):].strip())
            idx += 1
        elif ln.startswith(b'open ') or ln.startswith(b'set_option autoImplicit '):
            hdr.append(ln)
            idx += 1
        else:
            break
    if not hdr:
        return (), sec_bytes, ()
    tail = []
    end_idx = len(lines)
    for ns in reversed(ns_names):
        if end_idx > idx and lines[end_idx - 1].strip() == b'end ' + ns:
            tail.insert(0, lines[end_idx - 1])
            end_idx -= 1
        else:
            return (), sec_bytes, ()
    return tuple(hdr), b''.join(lines[idx:end_idx]), tuple(tail)


def emit(out, groups, ends, bodies, imports, full, *,
         option_lines=(), mutex_edges=None, check_pilot_sha=False,
         use_pilot_ids=False, wrap_all_sections=True, hoist_options=False):
    owner = {m: i for i, group in groups.items() for m in group}
    selected = select_entries(groups, imports, full, use_pilot_ids)
    if check_pilot_sha and len(selected) != 50:
        raise ValueError('Pilot membership changed')
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('Use an empty output directory')
    digest = hashlib.sha256()
    index = {}
    mutex_edges = mutex_edges or {}
    opt_block = list(option_lines)
    for i in sorted(selected):
        group = groups[i]
        header = dict.fromkeys(entry(owner[d]) if d in owner else d
                               for m in group for d in imports[m] if owner.get(d) != i)
        for dep in mutex_edges.get(i, ()):
            header.setdefault(entry(dep), None)
        parts = [('import ' + d + '\n').encode() for d in header]
        if opt_block:
            parts.extend(opt_block)
        if wrap_all_sections:
            if hoist_options:
                k = 0
                while k < len(group):
                    sec0 = bodies[group[k]] + b'\n' + ends[group[k]]
                    hdr, body0, tail = _split_coalesce_header(sec0)
                    if not hdr:
                        parts.extend([b'section\n', sec0, b'end\n'])
                        k += 1
                        continue
                    run_bodies = [body0]
                    j = k + 1
                    while j < len(group):
                        secj = bodies[group[j]] + b'\n' + ends[group[j]]
                        h2, b2, t2 = _split_coalesce_header(secj)
                        if h2 == hdr and t2 == tail:
                            run_bodies.append(b2)
                            j += 1
                        else:
                            break
                    if len(run_bodies) > 1:
                        parts.append(b'section\n')
                        parts.extend(hdr)
                        for rb in run_bodies:
                            parts.extend([b'section\n', rb, b'end\n'])
                        parts.extend(tail)
                        parts.append(b'end\n')
                    else:
                        parts.extend([b'section\n', sec0, b'end\n'])
                    k = j
            else:
                for m in group:
                    parts.extend([b'section\n'] + opt_block + [bodies[m], b'\n', ends[m], b'end\n'])
        else:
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
    if check_pilot_sha and digest.hexdigest() != PILOT_SHA256:
        raise ValueError('Generated pilot differs from the recorded digest')
    print(len(selected), sum(map(len, index.values())), digest.hexdigest())
    if full:
        print(' '.join(dict.fromkeys(entry(owner[r]) for r in ROOTS)))
    elif use_pilot_ids:
        print(entry(519))
    else:
        print(' '.join(dict.fromkeys(entry(owner[r]) for r in PILOT_ROOTS)))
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
    parser.add_argument('output', type=Path, nargs='?')
    parser.add_argument('sources', type=Path, nargs='*')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--dry-run', action='store_true',
                        help='compute plan, co-scheduling verification, and summary without writing Lean')
    parser.add_argument('--plan-summary', type=Path,
                        help='write JSON plan summary (pack count, peak estimates, Mathlib launches)')
    parser.add_argument('--coarse-ext', action='store_true',
                        help='coarsen external-import bin keys to top-level package strata (Rule 2)')
    parser.add_argument('--no-instance-split', action='store_true',
                        help='do not split packing strata on ordinary deriving/instance declarations (R2)')
    parser.add_argument('--hoist-options', action='store_true',
                        help='emit mode set_option lines once at file top instead of per member section (R2)')
    parser.add_argument('--mode', choices=('none', 's1', 's2'), default='s1',
                        help='option mode: s1 (Elab.async false), s2 (+debug.skipKernelTC true, requires --venue)')
    parser.add_argument('--venue', action='store_true',
                        help='venue packaging mode (required to enable Mode S2 debug.skipKernelTC true)')
    parser.add_argument('--legacy-pilot', action='store_true',
                        help='reproduce original 50-entry pilot SHA-256 without section-wrapping group[-1]')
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

    if args.mode == 's2' and not args.venue:
        parser.error('Mode S2 (debug.skipKernelTC true) is only allowed with --venue')
    if not args.dry_run and args.output is None:
        parser.error('specify output directory or --dry-run')
    if args.legacy_pilot and (args.full or args.coarse_ext or args.venue):
        parser.error('--legacy-pilot cannot be combined with --full, --coarse-ext, or --venue')
    if args.legacy_pilot:
        args.mode = 'none'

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

    option_lines = mode_option_lines(args.mode, args.venue)
    option_bytes = 0 if args.hoist_options else sum(len(x) for x in option_lines)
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
    if args.coarse_ext or args.venue:
        solo.update(m for m in HISTORICAL_STRESS_SOLO if m in bodies)
    parents = siblings if args.parts_per_entry else {}

    # Compute baseline (uncoarsened) plan for Mathlib launch comparison.
    base_plan, _ = make_plan(bodies, imports, parents=parents, solo=solo,
                             cap=args.parts_per_entry or 1, coarse_ext=False,
                             option_bytes=option_bytes)
    base_groups = dict(enumerate(base_plan))
    base_mathlib = sum(pack_uses_mathlib(base_groups, imports).values())

    plan, ends = make_plan(bodies, imports, parents=parents, solo=solo,
                           cap=args.parts_per_entry or 1, coarse_ext=args.coarse_ext,
                           option_bytes=option_bytes,
                           no_instance_split=args.no_instance_split)
    use_pilot_ids = archive and args.legacy_pilot
    groups = pilot_groups(plan) if use_pilot_ids else dict(enumerate(plan))
    selected = select_entries(groups, imports, args.full, use_pilot_ids)
    uses_mathlib = pack_uses_mathlib(groups, imports)
    mathlib_packs = sum(1 for i in selected if uses_mathlib[i])
    mutex_edges, est_peak, max_corun_B = compute_mutex_edges(
        groups, selected, imports, hashes, peaks)

    summary = {
        'mode': args.mode,
        'venue': args.venue,
        'coarse_ext': args.coarse_ext,
        'no_instance_split': args.no_instance_split,
        'hoist_options': args.hoist_options,
        'modules': sum(len(groups[i]) for i in selected),
        'baseline_packs': len(base_plan),
        'packs': len(selected),
        'packs_removed': len(base_plan) - len(selected),
        'singletons': sum(1 for i in selected if len(groups[i]) == 1),
        'baseline_mathlib_launches': base_mathlib,
        'mathlib_launches': mathlib_packs,
        'mathlib_launches_removed': base_mathlib - mathlib_packs,
        'non_mathlib_launches': len(selected) - mathlib_packs,
        'mutex_edges_added': sum(len(v) for v in mutex_edges.values()),
        'max_pack_peak_GiB': round(max((est_peak[i] for i in selected), default=0) / GIB, 3),
        'max_corun_pair_GiB': round(max_corun_B / GIB, 3),
        'co_run_limit_GiB': round(CO_RUN_LIMIT_B / GIB, 3),
    }

    if args.dry_run:
        print(json.dumps(summary, indent=2))
    else:
        index = emit(
            args.output, groups, ends, bodies, imports, args.full,
            option_lines=option_lines,
            mutex_edges={} if args.legacy_pilot else mutex_edges,
            check_pilot_sha=args.legacy_pilot,
            use_pilot_ids=use_pilot_ids,
            wrap_all_sections=not args.legacy_pilot,
            hoist_options=args.hoist_options,
        )
        if args.forecast:
            forecast(args.forecast, index, hashes, peaks, args.merge_bytes)
        if args.report_probes:
            report_probes(index, args.report_probes)
        if args.index:
            args.index.write_text(json.dumps(index, indent=2) + '\n')

    if args.plan_summary:
        args.plan_summary.write_text(json.dumps(summary, indent=2) + '\n')


if __name__ == '__main__':
    main()
