#!/usr/bin/env python3
"""Materialize `shrincs_block` sites into plain Lean `abbrev <id>.res` + `theorem <id> := by rfl`.

Eliminates native `elab`/`implemented_by`/`unsafe` (`Alias29RvTactic`) from the
submission closure by running `shrincs_block` sites once under a dev build via
`generators/ShrincsBlockEmit.lean` (`lake env lean`) and rewriting the source
files with compact, DAG-shared `let`-bound `Result` literals.

Workflow:
  1. Inspect / select sample:
       python3 -B generators/MaterializeShrincsBlock.py --scan --closure-root SignLogCompleteAssembly2752
  2. Dump evaluated `Result` literals under a dev build (e.g. 20-site sample first):
       python3 -B generators/MaterializeShrincsBlock.py --sample-20 --dump /tmp/sb20.json
  3. Apply to source files, drop `Alias29RvTactic`, and emit a verification probe:
       python3 -B generators/MaterializeShrincsBlock.py --sample-20 --apply /tmp/sb20.json \\
         --drop-tactic --write-probe src/ShrincsBlockSample20Probe2752.lean
  4. Or run all steps in one shot:
       python3 -B generators/MaterializeShrincsBlock.py --sample-20 --run \\
         --dump /tmp/sb20.json --drop-tactic --write-probe src/ShrincsBlockSample20Probe2752.lean
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import deque
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = REPO_ROOT / 'src'
EMIT_LEAN = REPO_ROOT / 'generators' / 'ShrincsBlockEmit.lean'

SB_RE = re.compile(r'^shrincs_block\s+(\S+)\s*:=\s*(.+)$')
IMP_RE = re.compile(r'^(?:public\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
NS_RE = re.compile(r'^namespace\s+([A-Za-z0-9_.]+)\s*$')
END_RE = re.compile(r'^end(?:\s+([A-Za-z0-9_.]+))?\s*$')
SEC_RE = re.compile(r'^(?:noncomputable\s+)?section(?:\s+[A-Za-z0-9_.]+)?\s*$')

# Stratified 20-site sample:
#   - VerifierPositionCode (10 sites: 6 symRun incl. 1-instr + all 4 pathRun sites)
#   - Alias29DpTab (10 sites: medium/large symRun up to 30 instructions)
SAMPLE_20_MODULES = ['VerifierPositionCode', 'Alias29DpTab']


def parse_sites(path: Path) -> list[dict]:
    """Return list of {id, rhs, line_no, full_name} for every `shrincs_block` in `path`."""
    lines = path.read_text(encoding='utf-8').splitlines()
    ns_stack: list[tuple[str, str]] = []  # ('ns' | 'sec', name)
    sites = []
    for idx, ln in enumerate(lines, 1):
        s = ln.strip()
        m_ns = NS_RE.match(s)
        if m_ns and not ln.startswith((' ', '\t')):
            for part in m_ns.group(1).split('.'):
                ns_stack.append(('ns', part))
            continue
        if SEC_RE.match(s) and not ln.startswith((' ', '\t')):
            parts = s.split()
            ns_stack.append(('sec', parts[-1] if len(parts) >= 2 and parts[-1] != 'section' else ''))
            continue
        m_end = END_RE.match(s)
        if m_end and not ln.startswith((' ', '\t')):
            end_name = m_end.group(1)
            if end_name:
                # Pop matching namespace/section components
                end_parts = end_name.split('.')
                for _ in end_parts:
                    if ns_stack:
                        ns_stack.pop()
            else:
                if ns_stack:
                    ns_stack.pop()
            continue
        m_sb = SB_RE.match(ln)
        if m_sb:
            ident, rhs = m_sb.group(1), m_sb.group(2).strip()
            ns_prefix = '.'.join(name for kind, name in ns_stack if kind == 'ns')
            full_name = f'{ns_prefix}.{ident}' if ns_prefix else ident
            sites.append({
                'id': ident,
                'rhs': rhs,
                'line_no': idx,
                'full_name': full_name,
            })
    return sites


def closure_modules(root: str) -> set[str]:
    """Return transitive local module closure from `root` in `src/`."""
    seen = {root}
    q = deque([root])
    while q:
        m = q.popleft()
        p = SRC_DIR / (m.replace('.', '/') + '.lean')
        if not p.is_file():
            continue
        txt = p.read_text(encoding='utf-8')
        for im in IMP_RE.findall(txt):
            ip = SRC_DIR / (im.replace('.', '/') + '.lean')
            if ip.is_file() and im not in seen:
                seen.add(im)
                q.append(im)
    return seen


def discover_modules(closure_root: str | None = None) -> dict[str, list[dict]]:
    """Find all modules in `src/` containing `shrincs_block` invocations."""
    allowed = closure_modules(closure_root) if closure_root else None
    found: dict[str, list[dict]] = {}
    for p in sorted(SRC_DIR.glob('*.lean')):
        if p.name == 'Alias29RvTactic.lean':
            continue
        mod = p.stem
        if allowed is not None and mod not in allowed:
            continue
        sites = parse_sites(p)
        if sites:
            found[mod] = sites
    return found


def dump_via_lean(target_mods: dict[str, list[dict]], out_json: Path,
                  max_site_bytes: int = 65536) -> dict:
    """Run a dev-build Lean `#eval` probe to dump DAG-shared `Result` literals."""
    if not EMIT_LEAN.is_file():
        raise FileNotFoundError(f'Missing {EMIT_LEAN}')
    emit_src = EMIT_LEAN.read_text(encoding='utf-8')
    # Build a single probe file that embeds `ShrincsBlockEmit` and imports all target modules.
    imports = ['import Alias29RvPath', 'import Std.Data.HashMap']
    for mod in sorted(target_mods):
        imports.append(f'import {mod}')
    body_lines = [
        ln for ln in emit_src.splitlines()
        if not ln.startswith('import ')
    ]
    eval_lines = [
        '',
        'open ShrincsGolfCandidate.M167_2832.Machine.Rv.Emit in',
        '#eval do',
    ]
    for mod in sorted(target_mods):
        for site in target_mods[mod]:
            eval_lines.append(
                f'  emitLine "{mod}" "{site["id"]}" {site["full_name"]}.res'
            )
    probe_text = '\n'.join(imports + [''] + body_lines + eval_lines) + '\n'

    with tempfile.NamedTemporaryFile(
        mode='w', suffix='.lean', prefix='shrincs_dump_', dir=REPO_ROOT, delete=False
    ) as tf:
        tf.write(probe_text)
        probe_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ['lake', 'env', 'lean', str(probe_path)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            sys.stderr.write(proc.stdout)
            sys.stderr.write(proc.stderr)
            raise RuntimeError(f'lake env lean failed (rc={proc.returncode})')
    finally:
        probe_path.unlink(missing_ok=True)

    dumped: dict[str, dict[str, dict]] = {}
    prefix = 'SHRINCS_DUMP_JSON '
    for ln in proc.stdout.splitlines():
        if ln.startswith(prefix):
            rec = json.loads(ln[len(prefix):])
            dumped.setdefault(rec['mod'], {})[rec['id']] = rec

    # Verify completeness and report stats
    total_sites = 0
    total_bytes = 0
    huge_sites = []
    for mod, sites in sorted(target_mods.items()):
        for site in sites:
            rec = dumped.get(mod, {}).get(site['id'])
            if rec is None:
                raise RuntimeError(f'Missing dump record for {mod}.{site["id"]}')
            total_sites += 1
            total_bytes += rec['bytes']
            if rec['bytes'] > max_site_bytes:
                huge_sites.append((mod, site['id'], rec['bytes']))

    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(dumped, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'[dump] {len(target_mods)} modules, {total_sites} sites, '
          f'total literal bytes = {total_bytes:,} B ({total_bytes/1024:.1f} KiB), '
          f'huge (>{max_site_bytes:,} B) = {len(huge_sites)}')
    for mod, sid, sz in huge_sites:
        print(f'  HUGE: {mod}.{sid} = {sz:,} B (consider moving into Lean)')
    return dumped


def apply_dump(target_mods: dict[str, list[dict]], dumped: dict,
               *, proof_tactic: str = 'rfl', drop_tactic: bool = False,
               max_site_bytes: int = 65536, dry_run: bool = False) -> dict:
    """Rewrite target modules in `src/` using dumped literals."""
    total_old = 0
    total_new = 0
    replaced_sites = 0
    skipped_huge = []

    for mod, sites in sorted(target_mods.items()):
        p = SRC_DIR / (mod.replace('.', '/') + '.lean')
        old_src = p.read_text(encoding='utf-8')
        old_bytes = len(old_src.encode('utf-8'))
        mod_dump = dumped.get(mod, {})

        out_lines = []
        mod_replaced = 0
        for ln in old_src.splitlines():
            m_sb = SB_RE.match(ln)
            if m_sb:
                ident, rhs = m_sb.group(1), m_sb.group(2).strip()
                rec = mod_dump.get(ident)
                if rec is None:
                    raise RuntimeError(f'No dump entry for {mod}.{ident}')
                if rec['bytes'] > max_site_bytes:
                    skipped_huge.append((mod, ident, rec['bytes']))
                    out_lines.append(ln)
                    continue
                lit = rec['literal']
                # Indent literal nicely under abbrev
                lit_indented = '\n'.join('  ' + l for l in lit.splitlines())
                out_lines.append(
                    f'abbrev {ident}.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :='
                )
                out_lines.append(lit_indented)
                out_lines.append(
                    f'theorem {ident} : ({rhs}) = some {ident}.res := by {proof_tactic}'
                )
                mod_replaced += 1
                replaced_sites += 1
            else:
                out_lines.append(ln)

        new_src = '\n'.join(out_lines) + ('\n' if old_src.endswith('\n') else '')
        if drop_tactic and mod_replaced == len(sites):
            new_src = re.sub(r'^import Alias29RvTactic\b', 'import Alias29RvPath', new_src, flags=re.M)

        new_bytes = len(new_src.encode('utf-8'))
        total_old += old_bytes
        total_new += new_bytes
        if not dry_run:
            p.write_text(new_src, encoding='utf-8')
        print(f'  {mod}: {mod_replaced}/{len(sites)} sites, '
              f'{old_bytes:,} -> {new_bytes:,} B ({new_bytes - old_bytes:+,} B)')

    # When dropping tactic across all sites, swap direct importers of Alias29RvTactic
    # once no shrincs_block sites remain in src/.
    if drop_tactic and not skipped_huge and not dry_run:
        remaining = discover_modules()
        if not remaining:
            swapped = 0
            for p in sorted(SRC_DIR.glob('*.lean')):
                if p.name == 'Alias29RvTactic.lean':
                    continue
                txt = p.read_text(encoding='utf-8')
                if re.search(r'^import Alias29RvTactic\b', txt, flags=re.M):
                    new_txt = re.sub(r'^import Alias29RvTactic\b', 'import Alias29RvPath', txt, flags=re.M)
                    p.write_text(new_txt, encoding='utf-8')
                    swapped += 1
            print(f'[drop-tactic] Swapped import Alias29RvTactic -> Alias29RvPath in {swapped} direct importers.')

    print(f'[apply] {replaced_sites} sites materialized, '
          f'delta = {total_new - total_old:+,} B ({(total_new - total_old)/1024:+.1f} KiB), '
          f'skipped huge = {len(skipped_huge)}')
    return {
        'replaced_sites': replaced_sites,
        'old_bytes': total_old,
        'new_bytes': total_new,
        'delta_bytes': total_new - total_old,
        'skipped_huge': skipped_huge,
    }


def write_probe(target_mods: dict[str, list[dict]], probe_path: Path) -> None:
    """Emit a Lean probe module importing all materialized modules and printing axioms."""
    lines = [f'import {mod}' for mod in sorted(target_mods)]
    lines.append('')
    lines.append('/-! Auto-generated `shrincs_block` materialization probe (`GATE.time` + axiom check). -/')
    lines.append('namespace Alias29.U2752.ShrincsBlockProbe')
    for mod in sorted(target_mods):
        for site in target_mods[mod]:
            lines.append(f'#print axioms {site["full_name"]}')
    lines.append('end Alias29.U2752.ShrincsBlockProbe')
    lines.append('')
    probe_path.parent.mkdir(parents=True, exist_ok=True)
    probe_path.write_text('\n'.join(lines), encoding='utf-8')
    print(f'[probe] Wrote {probe_path} ({sum(len(v) for v in target_mods.values())} #print axioms)')


def self_test() -> None:
    """Pure-Python sanity check on all `shrincs_block` modules in `src/`."""
    all_mods = discover_modules()
    assert len(all_mods) >= 200, f'Expected >=200 modules, got {len(all_mods)}'
    sample = {m: all_mods[m] for m in SAMPLE_20_MODULES}
    n_sites = sum(len(v) for v in sample.values())
    assert n_sites == 20, f'Expected 20 sample sites, got {n_sites}'
    # Verify fake dump + dry-run apply round-trip
    fake_dump = {
        m: {
            s['id']: {
                'mod': m, 'id': s['id'], 'bytes': 42,
                'dag_nodes': 1, 'let_bindings': 0, 'tree_nodes': 1,
                'literal': '⟨⟨RegFile.init, [], []⟩, (.c 0#64), .ecall, 0, 0⟩',
            }
            for s in sites
        }
        for m, sites in sample.items()
    }
    res = apply_dump(sample, fake_dump, drop_tactic=True, dry_run=True)
    assert res['replaced_sites'] == 20 and not res['skipped_huge']
    print(f'SELF_TEST_OK: {len(all_mods)} total modules '
          f'({sum(len(v) for v in all_mods.values())} sites), sample-20 verified.')


def main() -> None:
    ap = argparse.ArgumentParser(description='Materialize shrincs_block sites into plain Lean.')
    ap.add_argument('--scan', action='store_true', help='List modules and site counts')
    ap.add_argument('--self-test', action='store_true', help='Run pure-Python self-test')
    ap.add_argument('--closure-root', help='Restrict to transitive local closure of this root module')
    ap.add_argument('--sample-20', action='store_true',
                    help=f'Select stratified 20-site sample ({", ".join(SAMPLE_20_MODULES)})')
    ap.add_argument('--modules', nargs='+', help='Explicit list of module names')
    ap.add_argument('--all', action='store_true', help='Select all shrincs_block modules')
    ap.add_argument('--dump', type=Path, help='Dump evaluated literals via lake env lean to JSON')
    ap.add_argument('--apply', type=Path, help='Apply literals from dump JSON to src/*.lean')
    ap.add_argument('--run', action='store_true', help='Run --dump followed by --apply')
    ap.add_argument('--proof-tactic', default='rfl',
                    help='Proof tactic for materialized equality (default: rfl; e.g. "decide +kernel")')
    ap.add_argument('--drop-tactic', action='store_true',
                    help='Replace `import Alias29RvTactic` with `import Alias29RvPath`')
    ap.add_argument('--max-site-bytes', type=int, default=65536,
                    help='Flag/skip sites whose literal exceeds this many bytes (default: 65536)')
    ap.add_argument('--write-probe', type=Path,
                    help='Emit a Lean probe module with `#print axioms` on all target sites')
    ap.add_argument('--dry-run', action='store_true', help='Do not modify src/*.lean during --apply')
    args = ap.parse_args()

    if args.self_test:
        self_test()
        return

    all_mods = discover_modules(args.closure_root)
    if args.scan:
        total = sum(len(v) for v in all_mods.values())
        print(f'Modules: {len(all_mods)}, total shrincs_block sites: {total}')
        for m in SAMPLE_20_MODULES:
            if m in all_mods:
                print(f'  sample-20 member: {m} ({len(all_mods[m])} sites)')
        return

    if args.sample_20:
        target_mods = {m: all_mods[m] for m in SAMPLE_20_MODULES if m in all_mods}
    elif args.modules:
        target_mods = {m: all_mods[m] for m in args.modules}
    elif args.all or args.closure_root:
        target_mods = all_mods
    else:
        ap.error('Specify one of --scan, --self-test, --sample-20, --modules, --all, or --closure-root')

    dumped = None
    if args.run:
        if not args.dump:
            ap.error('--run requires --dump <path.json>')
        dumped = dump_via_lean(target_mods, args.dump, max_site_bytes=args.max_site_bytes)
        apply_dump(target_mods, dumped, proof_tactic=args.proof_tactic,
                   drop_tactic=args.drop_tactic, max_site_bytes=args.max_site_bytes,
                   dry_run=args.dry_run)
    else:
        if args.dump:
            dumped = dump_via_lean(target_mods, args.dump, max_site_bytes=args.max_site_bytes)
        if args.apply:
            dumped = json.loads(args.apply.read_text(encoding='utf-8'))
            apply_dump(target_mods, dumped, proof_tactic=args.proof_tactic,
                       drop_tactic=args.drop_tactic, max_site_bytes=args.max_site_bytes,
                       dry_run=args.dry_run)

    if args.write_probe:
        write_probe(target_mods, args.write_probe)


if __name__ == '__main__':
    main()
