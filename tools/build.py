#!/usr/bin/env python3
"""Check the uniform2754 import closure in dependency order.

Every module of this repository lives in src/: flat modules as src/<Module>.lean,
dotted ones as src/A/B/C.lean. That includes the seven upstream shrincs.golf modules
vendored as src/ShrincsGolf.lean and src/ShrincsGolf/*.lean. Any import that is not found
in src/ is treated as external (Mathlib, VCVio, RiscvZkvm, Lean, Std) and must already
exist as an .olean on LEAN_PATH, so run this script under `lake env`, after building the
external modules the closure imports (`--external-targets` prints them as Lake targets):

    lake exe cache get            # Mathlib build cache
    lake build $(python3 tools/build.py --external-targets)
    lake env python3 tools/build.py Uniform2754Roots

(or under `lake env` of a Layr-Labs/shrincs.golf checkout at the commit named in
lakefile.toml, which has the same dependency pins). Each module is compiled with
`lean -R src -o .build/<Module>.olean`; results are cached in .build/ by a hash of
the source and of its imports, so reruns only check what changed. The vendored
ShrincsGolf modules get `-DautoImplicit=false`, the option upstream builds them with
(and the one lakefile.toml sets for them); every other module uses Lean's defaults.

Generated tables. The large generated table modules are not in src/; tables/EXCLUDED.csv
lists them. An import of one of them is an "excluded table" reference: --check-imports
counts these separately from UNRESOLVED imports, and checking a module whose closure
reaches one stops with the list of tables it needs (regenerate them into src/ with the
scripts in generators/, or wait for the Lean definitions that replace them).
Environment: UNIFORM_LEAN_THREADS (default min(4, cpus)) sets `lean -j`.
"""
from collections import deque
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
from threading import Lock
import argparse, hashlib, json, os, re, subprocess, sys, time

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / 'src'
OUT = ROOT / '.build'


# Match dotted names as a single token. Keep quotes until after checking keywords.
_COMPONENT = r"(?:[\w'!?]+|«[\w'!?-]+»)"
_HEADER_NAME = re.compile(rf"{_COMPONENT}(?:\.{_COMPONENT})*")


def header_tokens(text):
    """Read lazily so comments can occur between any two header tokens."""
    i, n = 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith('/-', i): depth += 1; i += 2
                elif text.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
            continue
        if text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j + 1; continue
        if text[i].isspace(): i += 1; continue
        match = _HEADER_NAME.match(text, i)
        if not match: return
        yield match.group()
        i = match.end()


def header_imports(text):
    """Stop at the first command; ignore examples in comments (e.g. Uniform2754HighLoadCarrierKey)."""
    out = []
    tokens = header_tokens(text)
    for token in tokens:
        if token in ('module', 'prelude'): continue
        while token in ('public', 'meta', 'private'):
            token = next(tokens, None)
        if token != 'import': break
        name = next(tokens, None)
        if name == 'all': name = next(tokens, None)
        if not name: break
        out.append(name.replace('«', '').replace('»', ''))
    return out


# Vendored upstream modules: Lake builds them in their own library (lakefile.toml) with
# the options upstream uses, so they are left out of the Uniform2754 globs.
VENDORED_ROOT = 'ShrincsGolf'
VENDORED_ARGS = ['-DautoImplicit=false']

# Non-local import roots recognized by the source inventory, buildable set and scheduler.
EXTERNAL_ROOTS = ('Init', 'Lean', 'Std', 'Mathlib', 'VCVio', 'RiscvZkvm')


def is_vendored(mod):
    return mod == VENDORED_ROOT or mod.startswith(VENDORED_ROOT + '.')


def src_path(mod):
    return SRC / (mod.replace('.', '/') + '.lean')


def lean_path_dirs():
    return [Path(p) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]


def package_marker(directory, package):
    """Lean.SearchPath.findWithExt picks the first package, not the first complete path."""
    folder = directory / package
    if folder.is_dir(): return folder
    obj = directory / (package + '.olean')
    if obj.exists(): return obj
    return None


def external_exists(mod, dirs):
    package = mod.partition('.')[0]
    for d in dirs:
        if package_marker(d, package):
            return (d / (mod.replace('.', '/') + '.olean')).is_file()
    return False


def excluded_tables():
    f = ROOT / 'tables' / 'EXCLUDED.csv'
    if not f.exists(): return set()
    import csv
    with open(f, newline='') as h:
        return {r['module'] for r in csv.DictReader(h)}


def uniform_globs(text):
    """Locate the generated block in this repository's line-oriented Lake file."""
    # Stop at the next table header, even when this library has no globs.
    sections = re.finditer(r'^\[\[lean_lib\]\]\n.*?(?=^[ \t]*\[|\Z)', text, re.M | re.S)
    libraries = [s for s in sections if re.search(r'^name = "Uniform2754"$', s.group(), re.M)]
    if len(libraries) != 1:
        raise ValueError('lakefile.toml: expected one Uniform2754 library')
    library = libraries[0]
    pattern = re.compile(r'^globs = \[\n.*?^\]\n', re.M | re.S)
    blocks = list(pattern.finditer(text, library.start(), library.end()))
    if len(blocks) != 1:
        raise ValueError('lakefile.toml: expected one generated globs block in Uniform2754')
    return blocks[0]


def all_modules():
    return sorted('.'.join(p.relative_to(SRC).with_suffix('').parts) for p in SRC.rglob('*.lean'))


def local_order(deps, *, cycle_status=1):
    """Check for cycles before reporting or building any part of the closure."""
    try:
        return list(TopologicalSorter(deps).static_order())
    except CycleError as exc:
        # graphlib follows dependency -> importer; show the imports as written.
        print("local import cycle: " + " -> ".join(reversed(exc.args[1])), file=sys.stderr)
        sys.exit(cycle_status)


def source_size(order, absent, external):
    """Measure local Lean sources only, not an assembled submission or its dependencies."""
    max_entries, max_file, max_total = 1000, 8 * 1024**2, 32 * 1024**2
    sizes = {}
    directories = set()
    for mod in order:
        path = src_path(mod)
        rel = path.relative_to(SRC)
        sizes[rel] = path.stat().st_size
        directories.update(rel.parents)
    directories.discard(Path('.'))  # Exclude src/ itself.
    entries = len(sizes) + len(directories)
    total = sum(sizes.values())
    largest = max(sizes.values(), default=0)
    print(f'{entries}/{max_entries} entries ({len(sizes)} files, {len(directories)} directories)')
    print(f'{total}/{max_total} bytes total; {largest}/{max_file} bytes largest file')
    for path, size in sorted(sizes.items()):
        if size > max_file:
            print(f'oversized: {path} ({size} bytes)')

    # An absent local import must not silently count as an external dependency.
    unknown = {m for m in external if m.split('.')[0] not in EXTERNAL_ROOTS}
    if absent or unknown:
        print('incomplete: counts are lower bounds for the local source closure')
        for label, names in [('excluded tables', absent), ('unknown imports', unknown)]:
            if names:
                sample = ', '.join(sorted(names)[:10])
                print(f'{len(names)} {label}:', sample + (' ...' if len(names) > 10 else ''))
        return 2
    return int(entries > max_entries or total > max_total or largest > max_file)


def check_parallel(deps, check):
    """Run at most two checks. Release importers only after successful cache publication."""
    from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

    graph = TopologicalSorter(deps)
    graph.prepare()
    ready = deque()
    running = {}
    workers = 2
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(running) < workers:
                module = ready.popleft()
                running[pool.submit(check, module)] = module
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()  # On failure, stop dispatching and wait for the other check.
                graph.done(running.pop(future))


def report_timings(total, compiled, wall, json_path=None):
    """Report only this invocation, not earlier entries in .build/runs.jsonl."""
    peak = None
    if compiled and sys.platform == 'linux':
        import resource
        # Linux reports the largest child, not the sum of concurrent processes.
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    hits = total - len(compiled)
    if json_path is not None:
        with json_path.open('x', encoding='utf-8') as f:
            json.dump({'compiled': [name for _, name in compiled], 'cache_hits': hits,
                       'wall_seconds': wall, 'peak_child_kib': peak}, f)
        return
    lines = ['### Local Lean build', '',
             f'{len(compiled)} compiled, {hits} cache hits; wall time: {wall:.2f} s']
    if peak is not None:
        lines[-1] += f'; peak child RSS: {peak} KiB'
    if compiled:
        lines.extend(['', 'Slowest modules:', ''])
        for seconds, module in sorted(compiled, key=lambda row: (-row[0], row[1]))[:5]:
            lines.append(f'    {seconds:.2f} s  {module}')
    report = '\n'.join(lines)
    print(report)
    summary = os.environ.get('GITHUB_STEP_SUMMARY')
    if summary:
        with open(summary, 'a', encoding='utf-8') as f:
            print(report, file=f)


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0], allow_abbrev=False)
    parser.add_argument('targets', nargs='*', metavar='MODULE',
                        help='roots to check (default: Uniform2754Roots; all modules for '
                             '--check-imports and --missing-tables)')
    parser.add_argument('--parallel', action='store_true',
                        help='build up to two independent modules at once (default: one)')
    timing = parser.add_mutually_exclusive_group()
    timing.add_argument('--timings', action='store_true',
                        help='summarize this build on stdout and in GITHUB_STEP_SUMMARY if set')
    timing.add_argument('--timings-json', type=Path, metavar='FILE',
                        help='write timing data to a new JSON file instead of Markdown')
    for flag, help_text in (
        ('--plan', 'print the number of modules and stop'),
        ('--source-size', 'measure local sources without Lean (exit 0 within limits, '
                          '1 over a size or entry limit, 2 incomplete or conflicting options)'),
        ('--check-imports', 'only verify imports against src/ and .olean files on LEAN_PATH'),
        ('--lake-globs', 'print the Uniform2754 library globs, excluding vendored modules'),
        ('--external-targets', 'print non-Mathlib external imports as +Module Lake targets'),
        ('--missing-tables', 'report excluded tables, their importers and transitive counts'),
    ):
        parser.add_argument(flag, dest='flags', action='append_const', const=flag, help=help_text)
    args = parser.parse_intermixed_args(argv)
    flags = set(args.flags or [])
    timed = args.timings or args.timings_json is not None
    if timed and flags:
        option = '--timings' if args.timings else '--timings-json'
        parser.error(f'{option} cannot be combined with report modes')
    if args.parallel and flags:
        parser.error('--parallel cannot be combined with report modes')
    if '--source-size' in flags and len(flags) > 1:
        print('--source-size cannot be combined with other modes')
        sys.exit(2)
    if '--check-imports' in flags:
        conflicts = flags - {'--check-imports', '--plan'}
        if conflicts:
            parser.error('--check-imports cannot be combined with ' + ', '.join(sorted(conflicts)))
    if '--lake-globs' in flags:
        print('globs = [\n' + ''.join(f'  "{m}",\n' for m in all_modules() if not is_vendored(m)) + ']')
        return
    try:
        threads = int(os.environ.get('UNIFORM_LEAN_THREADS', min(4, os.cpu_count() or 1)))
        if threads < 1: raise ValueError
    except ValueError:
        sys.exit('UNIFORM_LEAN_THREADS must be a positive integer')
    targets = args.targets
    if not targets:
        targets = all_modules() if flags & {'--check-imports', '--missing-tables'} else ['Uniform2754Roots']
    dirs = [] if '--source-size' in flags else lean_path_dirs()
    tables = excluded_tables()
    deps, external, missing, absent, pending = {}, {}, {}, {}, list(targets)
    while pending:
        k = pending.pop()
        if k in deps: continue
        if not src_path(k).exists():
            if k in tables:  # a target that is itself an excluded table
                absent.setdefault(k, set()); deps[k] = []; continue
            if '--source-size' in flags:
                print('incomplete: missing target', k)
                sys.exit(2)
            sys.exit('Missing module ' + k)
        local = []
        for imp in header_imports(src_path(k).read_text(errors='replace')):
            if src_path(imp).exists(): local.append(imp)
            elif imp in tables: absent.setdefault(imp, set()).add(k)
            else:
                external.setdefault(imp, set()).add(k)
                if dirs and not external_exists(imp, dirs): missing.setdefault(imp, set()).add(k)
        deps[k] = sorted(set(local)); pending.extend(deps[k])
    deps = {k: v for k, v in deps.items() if src_path(k).exists()}
    order = local_order(deps, cycle_status=2 if '--source-size' in flags else 1)
    if '--source-size' in flags:
        sys.exit(source_size(order, absent, external))
    # modules whose closure reaches an excluded table
    direct = {m for by in absent.values() for m in by}
    rdeps = {}
    for k, v in deps.items():
        for x in v: rdeps.setdefault(x, set()).add(k)
    reach, stack = set(direct), list(direct)
    while stack:
        for y in rdeps.get(stack.pop(), ()):
            if y not in reach: reach.add(y); stack.append(y)
    refs = sum(map(len, absent.values()))
    if '--missing-tables' in flags:
        for imp, by in sorted(absent.items()):
            names = ': ' + ', '.join(sorted(by)[:5]) if by else ''
            print(f'excluded table {imp} imported by {len(by)} module(s){names}' + (' ...' if len(by) > 5 else ''))
        print(f'{refs} excluded-table references to {len(absent)} tables; {len(direct)} modules import one directly, '
              f'{len(reach)} reach one transitively (of {len(order)} checked)')
        return
    if '--external-targets' in flags:
        skip = ('Mathlib', 'Lean', 'Std', 'Init')
        print(' '.join('+' + m for m in sorted(external) if m.split('.')[0] not in skip))
        return
    print(len(order), 'modules,', len(external), 'external imports, with', threads, 'Lean threads per process')
    print(sum(map(is_vendored, order)), 'of them vendored from shrincs.golf (src/ShrincsGolf*)')
    if '--plan' in flags and '--check-imports' not in flags: return
    # OUT comes first, including packages this build will create on a cache miss.
    local_packages = {m.partition('.')[0] for m in order}
    for imp in sorted(external):
        package = imp.partition('.')[0]
        if package in local_packages:
            sys.exit(f'External import {imp} shares package {package} with local modules; '
                     'Lean cannot split a package across .build and LEAN_PATH.')
        cached = OUT / (imp.replace('.', '/') + '.olean')
        conflict = cached if cached.exists() else package_marker(OUT, package)
        if conflict:
            sys.exit(f'Local cache shadows external import {imp}: {conflict}\n'
                     'Restore the local source or move .build aside and rebuild.')
    if '--check-imports' in flags:
        if not dirs: sys.exit('LEAN_PATH is empty: run under `lake env`')
        for imp, by in sorted(missing.items()):
            print('UNRESOLVED', imp, 'imported by', ', '.join(sorted(by)[:5]))
        print(f'{len(missing)} unresolved; {refs} excluded-table references to {len(absent)} tables '
              f'({len(direct)} importing modules, {len(reach)} reaching one transitively; see --missing-tables)')
        sys.exit(1 if missing else 0)
    if missing:
        sys.exit('External modules not on LEAN_PATH: ' + ', '.join(sorted(missing)))
    if absent:
        sys.exit(f'{len(absent)} generated table module(s) in this closure are not in src/ (tables/EXCLUDED.csv): '
                 + ', '.join(sorted(absent)[:10]) + (' ...' if len(absent) > 10 else '')
                 + '\nRegenerate them into src/ with generators/, or check a root whose closure has none.')
    # The checker is also copied to isolated source trees without lean-toolchain.
    release = '4.33.1'
    try:
        version = subprocess.check_output(['lean', '--version'], text=True).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f'cannot run lean --version: {exc}')
    if not version.startswith(f'Lean (version {release},'):
        sys.exit(f'expected Lean {release}, got: {version}')

    OUT.mkdir(exist_ok=True)
    os.environ['LEAN_PATH'] = str(OUT) + os.pathsep + os.environ.get('LEAN_PATH', '')
    # Each module has one writer, and only completed imports are read.
    # Serialize progress lines and timing records, leaving Lean processes independent.
    stamp = {}
    output_lock = Lock()
    compiled = []
    start = time.monotonic()

    def check(k):
        dest = OUT / (k.replace('.', '/') + '.olean')
        dest.parent.mkdir(exist_ok=True, parents=True)
        tag = dest.with_suffix('.sha256')
        stamp[k] = hashlib.sha256(src_path(k).read_bytes() + ''.join(stamp[x] for x in deps[k]).encode()).hexdigest()
        if dest.exists() and tag.exists() and tag.read_text() == stamp[k]: return
        tag.unlink(missing_ok=True)
        with output_lock:
            print('Checking', k, flush=True)
        t0 = time.monotonic()
        extra = VENDORED_ARGS if is_vendored(k) else []
        subprocess.run(['lean', '-j', str(threads), *extra, '-R', str(SRC), '-o', str(dest), str(src_path(k))], check=True)
        elapsed = round(time.monotonic() - t0, 2)
        with output_lock, open(OUT / 'runs.jsonl', 'a') as f:
            f.write(json.dumps({'module': k, 'seconds': elapsed, 'lean_threads': threads}) + '\n')
            if timed:
                compiled.append((elapsed, k))
        tag.write_text(stamp[k])

    if args.parallel:
        check_parallel(deps, check)
    else:
        for k in order:
            check(k)
    if timed:
        report_timings(len(order), compiled, time.monotonic() - start, args.timings_json)


if __name__ == '__main__':
    main(sys.argv[1:])
