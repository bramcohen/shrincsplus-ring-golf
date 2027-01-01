#!/usr/bin/env python3
"""Single-entry-point 2,752-byte packaging pipeline: R4 -> R3 -> R1 -> R2.

Stages:
  R4 (tools/decl_shake.py): declaration-tree shake from root module/decl on --git-ref or --src-dir
  R3 (generators/Base85PackR3.py + src/Base85Codec2752.lean): Base-85 hex literal packing
  R1 (generators/MinSyntaxR1.py): lexer-safe delimiter tightening + internal identifier alpha-renaming
  R2 (generators/ReaderPack41.py): --coarse-ext --no-instance-split --hoist-options Mode S2 packing

Outputs a flat Lean 4 packaging copy in --out-dir (never modifies src/) plus a
Pack2752Check.lean probe that prints `#print axioms` on the target declaration(s),
and a JSON metrics summary (--summary-json).
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / 'generators'))
sys.path.insert(0, str(REPO_ROOT / 'tools'))

import Base85PackR3 as r3
import MinSyntaxR1 as r1
import ReaderPack41 as rp

LIMIT_BYTES = 32 * 1024 * 1024  # 33,554,432 B
LIMIT_FILE = 8 * 1024 * 1024    # 8,388,608 B
LIMIT_ENTRIES = 1000
FIXED_VENUE_ENTRIES = 3         # claim.json, Solution.lean, ShrincsGolfCandidate/

EXTERNAL_ROOTS = frozenset({
    'Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Aesop', 'Batteries',
    'ProofWidgets', 'Qq', 'VCVio', 'RiscvZkvm', 'ShrincsGolf',
})


def load_stage_sources(stage_dir: Path, roots: list[str]):
    """Load (bodies, imports) from stage_dir (never falling back to repo src/)."""
    todo = list(roots)
    bodies, imports = {}, {}
    while todo:
        name = todo.pop()
        if name in bodies or name.split('.')[0] in EXTERNAL_ROOTS:
            continue
        p = stage_dir / (name.replace('.', '/') + '.lean')
        if not p.is_file():
            raise FileNotFoundError(f'Missing non-external module in stage_dir: {name}')
        raw = p.read_bytes()
        src = raw.replace(b'\r\n', b'\n').replace(b'\r', b'\n')
        if name in {'PrepaidD', 'CreditAudit', 'History'}:
            def _ren(m):
                return {b'external': b'hAliasCharge',
                        b'externalMass': b'aliasChargeMass'}.get(m[0], m[0])
            src = re.sub(rb'--[^\n]*|\bexternal(?:Mass)?\b', _ren, src)
        deps = [v.split(b'--', 1)[0].decode().strip() for v in rp.HEADER.findall(src)]
        imports[name] = deps
        bodies[name] = rp.HEADER.sub(b'', src)
        todo.extend(deps)
    return bodies, imports


def dir_stats(d: Path):
    files = [p for p in d.rglob('*.lean') if p.is_file() and p.relative_to(d).parts[0] != 'ShrincsGolf']
    return len(files), sum(p.stat().st_size for p in files)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    src_grp = ap.add_mutually_exclusive_group(required=True)
    src_grp.add_argument('--git-ref', help='Git ref/SHA containing src/*.lean (e.g. 1e14956398)')
    src_grp.add_argument('--src-dir', type=Path, help='Local src/ directory')
    ap.add_argument('--roots', nargs='+', default=['SignLogCompleteAssembly2752'],
                    help='Root module name(s)')
    ap.add_argument('--root-decls', nargs='*', default=['images2752_certificate_of_inputs'],
                    help='Root declaration name(s) to preserve and check')
    ap.add_argument('--check-decl', default='Alias29.U2752.images2752_certificate_of_inputs',
                    help='Fully qualified declaration name for Pack2752Check.lean #print axioms')
    ap.add_argument('--out-dir', type=Path, required=True,
                    help='Output directory for packed Lean files (must be empty or nonexistent)')
    ap.add_argument('--mode', choices=('none', 's1', 's2'), default='s2',
                    help='ReaderPack41 option mode (default: s2)')
    ap.add_argument('--min-hex-digits', type=int, default=32,
                    help='Minimum hex digits for R3 Base-85 replacement (default: 32)')
    ap.add_argument('--skip-r4', action='store_true')
    ap.add_argument('--skip-r3', action='store_true')
    ap.add_argument('--skip-r1', action='store_true')
    ap.add_argument('--summary-json', type=Path, help='Optional JSON summary output path')
    args = ap.parse_args()

    t_start = time.perf_counter()
    if args.out_dir.exists() and any(args.out_dir.iterdir()):
        ap.error(f'--out-dir {args.out_dir} is not empty')

    workdir = Path(tempfile.mkdtemp(prefix='pack2752_'))
    metrics = {
        'git_ref': args.git_ref,
        'roots': args.roots,
        'root_decls': args.root_decls,
        'mode': args.mode,
        'stages': {},
    }

    try:
        # ── Stage 1: R4 (decl-tree shake) ──────────────────────────────────────
        stage_r4 = workdir / 'stage_r4'
        stage_r4.mkdir()
        t0 = time.perf_counter()
        cmd = [
            sys.executable, '-I', '-B', str(REPO_ROOT / 'tools' / 'decl_shake.py'),
            '--roots', *args.roots,
            '--out-dir', str(stage_r4),
            '--json',
        ]
        if args.git_ref:
            cmd += ['--git-ref', args.git_ref]
        else:
            cmd += ['--src-dir', str(args.src_dir)]
        if args.root_decls and not args.skip_r4:
            cmd += ['--root-decls', *args.root_decls]
        res = subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, check=True)
        r4_json = json.loads(res.stdout)
        r4_root = stage_r4 / 'src' if (stage_r4 / 'src').is_dir() else stage_r4
        r4_files, r4_bytes = dir_stats(r4_root)
        metrics['stages']['raw'] = {
            'files': r4_json.get('input_modules', r4_json.get('total_modules')),
            'bytes': r4_json.get('input_bytes', r4_json.get('total_bytes')),
        }
        metrics['stages']['r4_decl_shake'] = {
            'files': r4_files,
            'bytes': r4_bytes,
            'elapsed_s': round(time.perf_counter() - t0, 2),
            'decl_shake_report': r4_json,
        }
        print(f"[R4 decl-shake] {r4_files:,} files, {r4_bytes:,} B ({r4_bytes/1048576:.3f} MiB) in {time.perf_counter()-t0:.1f}s")

        # ── Stage 2: R3 (Base-85 hex literal packing) ──────────────────────────
        stage_r3 = workdir / 'stage_r3'
        stage_r3.mkdir()
        t0 = time.perf_counter()
        frozen_mods = set(args.roots) | {'Base85Codec2752'}
        r3_replaced = 0
        r3_saved = 0
        codec_needed = False
        for p in sorted(r4_root.rglob('*.lean')):
            rel = p.relative_to(r4_root)
            if rel.parts[0] == 'ShrincsGolf':
                continue
            mod = str(rel.with_suffix('')).replace('/', '.')
            dst = stage_r3 / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            src = p.read_text(encoding='utf-8')
            if args.skip_r3 or mod in frozen_mods:
                dst.write_text(src, encoding='utf-8')
            else:
                out_src, cnt, sav = r3.pack_hex_literals(src, min_hex_digits=args.min_hex_digits)
                if cnt > 0:
                    codec_needed = True
                    r3_replaced += cnt
                    r3_saved += sav
                dst.write_text(out_src, encoding='utf-8')
        if codec_needed:
            shutil.copy(REPO_ROOT / 'src' / 'Base85Codec2752.lean', stage_r3 / 'Base85Codec2752.lean')
        r3_files, r3_bytes = dir_stats(stage_r3)
        metrics['stages']['r3_base85'] = {
            'files': r3_files,
            'bytes': r3_bytes,
            'hex_literals_replaced': r3_replaced,
            'bytes_delta': r3_bytes - r4_bytes,
            'elapsed_s': round(time.perf_counter() - t0, 2),
        }
        print(f"[R3 Base-85]    {r3_files:,} files, {r3_bytes:,} B ({r3_bytes/1048576:.3f} MiB), "
              f"delta {r3_bytes - r4_bytes:+,} B, {r3_replaced:,} hex literals in {time.perf_counter()-t0:.1f}s")

        # ── Stage 3: R1 (delimiter tightening + identifier alpha-renaming) ─────
        stage_r1 = workdir / 'stage_r1'
        stage_r1.mkdir()
        t0 = time.perf_counter()
        file_texts = {}
        file_rels = {}
        for p in sorted(stage_r3.rglob('*.lean')):
            rel = p.relative_to(stage_r3)
            mod = str(rel.with_suffix('')).replace('/', '.')
            file_texts[mod] = p.read_text(encoding='utf-8')
            file_rels[mod] = rel
        if args.skip_r1:
            rename_map = {}
            for mod, src in file_texts.items():
                dst = stage_r1 / file_rels[mod]
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text(src, encoding='utf-8')
        else:
            frozen_syms = set(args.root_decls) | {
                'images2752_certificate_of_inputs', 'images2752_certificate_of_average',
                'installed_completeness', 'sub_completeness', 'decodeNat',
            }
            rename_map = r1.collect_rename_map(file_texts, frozen_syms, frozen_mods)
            for mod, src in file_texts.items():
                dst = stage_r1 / file_rels[mod]
                dst.parent.mkdir(parents=True, exist_ok=True)
                if mod == 'Base85Codec2752':
                    dst.write_text(r1.minify_source(src, {}, tighten_delims=True), encoding='utf-8')
                else:
                    dst.write_text(r1.minify_source(src, rename_map, tighten_delims=True), encoding='utf-8')
        r1_files, r1_bytes = dir_stats(stage_r1)
        metrics['stages']['r1_minsyntax'] = {
            'files': r1_files,
            'bytes': r1_bytes,
            'symbols_renamed': len(rename_map),
            'bytes_delta': r1_bytes - r3_bytes,
            'elapsed_s': round(time.perf_counter() - t0, 2),
        }
        print(f"[R1 minsyntax]  {r1_files:,} files, {r1_bytes:,} B ({r1_bytes/1048576:.3f} MiB), "
              f"delta {r1_bytes - r3_bytes:+,} B, {len(rename_map):,} symbols renamed in {time.perf_counter()-t0:.1f}s")

        # ── Stage 4: R2 (ReaderPack41 --coarse-ext --no-instance-split --hoist-options) ─
        t0 = time.perf_counter()
        bodies, imports = load_stage_sources(stage_r1, args.roots)
        opt_lines = rp.mode_option_lines(args.mode, venue=(args.mode == 's2'))
        plan, ends = rp.make_plan(
            bodies, imports,
            coarse_ext=True,
            option_bytes=0,
            no_instance_split=True,
        )
        groups = dict(enumerate(plan))
        owner = {m: i for i, g in groups.items() for m in g}

        args.out_dir.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256()
        pack_sizes = {}
        _opt_hb_re = re.compile(rb'^set_option maxHeartbeats (\d+)\s*$')
        _opt_rd_re = re.compile(rb'^set_option maxRecDepth (\d+)\s*$')
        _opt_ex_re = re.compile(rb'^set_option exponentiation\.threshold (\d+)\s*$')
        _opt_drop = {
            b'set_option Elab.async false',
            b'set_option linter.unusedVariables false',
        }
        for i in sorted(groups):
            group = groups[i]
            header = dict.fromkeys(
                rp.entry(owner[d]) if d in owner else d
                for m in group for d in imports[m] if owner.get(d) != i
            )
            parts = [('import ' + d + '\n').encode() for d in header]
            if opt_lines:
                parts.extend(opt_lines)
            # R2+: hoist standalone per-member set_option lines to pack top
            max_hb: int | None = None
            max_rd: int | None = None
            max_ex: int | None = None
            has_lint_false = False
            hoisted_bodies: list[tuple[str, bytes]] = []
            for m in group:
                kept = []
                for line in bodies[m].splitlines():
                    s = line.strip()
                    if s in _opt_drop:
                        if s == b'set_option linter.unusedVariables false':
                            has_lint_false = True
                        continue
                    if mm := _opt_hb_re.match(s):
                        v = int(mm.group(1))
                        if v == 0 or max_hb == 0:
                            max_hb = 0
                        else:
                            max_hb = v if max_hb is None else max(max_hb, v)
                        continue
                    if mm := _opt_rd_re.match(s):
                        v = int(mm.group(1))
                        max_rd = v if max_rd is None else max(max_rd, v)
                        continue
                    if mm := _opt_ex_re.match(s):
                        v = int(mm.group(1))
                        max_ex = v if max_ex is None else max(max_ex, v)
                        continue
                    kept.append(line)
                hoisted_bodies.append((m, b'\n'.join(kept)))
            if has_lint_false:
                parts.append(b'set_option linter.unusedVariables false\n')
            if max_hb is not None:
                parts.append(f'set_option maxHeartbeats {max_hb}\n'.encode())
            if max_rd is not None:
                parts.append(f'set_option maxRecDepth {max_rd}\n'.encode())
            if max_ex is not None:
                parts.append(f'set_option exponentiation.threshold {max_ex}\n'.encode())
            for m, body_b in hoisted_bodies:
                parts.extend([b'section\n', body_b, b'\n', ends[m], b'end\n'])
            data = b''.join(parts)
            if len(data) > LIMIT_FILE:
                raise ValueError(f'{rp.entry(i)} exceeds 8 MiB: {len(data):,} B')
            fn = rp.entry(i) + '.lean'
            (args.out_dir / fn).write_bytes(data)
            pack_sizes[fn] = len(data)
            digest.update((hashlib.sha256(data).hexdigest() + '  ' + fn + '\n').encode())

        # Emit Pack2752Check.lean probe for VM verification
        root_entries = list(dict.fromkeys(rp.entry(owner[r]) for r in args.roots if r in owner))
        probe_src = (
            ''.join(f'import {e}\n' for e in root_entries)
            + f'\n#print axioms {args.check_decl}\n'
        )
        (args.out_dir / 'Pack2752Check.lean').write_text(probe_src, encoding='utf-8')

        packed_files = len(pack_sizes)
        packed_entries = packed_files + FIXED_VENUE_ENTRIES
        packed_bytes = sum(pack_sizes.values())
        largest_file = max(pack_sizes.values(), default=0)
        largest_name = max(pack_sizes, key=pack_sizes.get) if pack_sizes else ''

        metrics['stages']['r2_pack'] = {
            'modules_packed': sum(len(g) for g in groups.values()),
            'pack_files': packed_files,
            'venue_entries': packed_entries,
            'packed_bytes': packed_bytes,
            'packed_MiB': round(packed_bytes / 1048576, 3),
            'largest_file': largest_name,
            'largest_bytes': largest_file,
            'root_entries': root_entries,
            'sha256': digest.hexdigest(),
            'clears_32MiB': packed_bytes <= LIMIT_BYTES,
            'clears_1000_entries': packed_entries <= LIMIT_ENTRIES,
            'clears_8MiB_file': largest_file <= LIMIT_FILE,
            'elapsed_s': round(time.perf_counter() - t0, 2),
        }
        metrics['total_elapsed_s'] = round(time.perf_counter() - t_start, 2)

        print(f"[R2 ReaderPack] {packed_files:,} pack files ({packed_entries:,}/{LIMIT_ENTRIES} venue entries), "
              f"{packed_bytes:,}/{LIMIT_BYTES:,} B ({packed_bytes/1048576:.3f}/32.000 MiB), "
              f"largest {largest_file:,} B ({largest_name}), root={root_entries}, sha256={digest.hexdigest()[:12]} "
              f"in {time.perf_counter()-t0:.1f}s")

        if args.summary_json:
            args.summary_json.parent.mkdir(parents=True, exist_ok=True)
            args.summary_json.write_text(json.dumps(metrics, indent=2) + '\n', encoding='utf-8')
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


if __name__ == '__main__':
    main()
