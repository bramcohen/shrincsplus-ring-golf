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
    ap.add_argument('--emit-venue', action='store_true',
                    help='Stage full shrincs.golf venue submission layout '
                         '(claim.json, Solution.lean, ShrincsGolfCandidate/*.lean)')
    ap.add_argument('--claim-S', type=int, default=2752,
                    help='Signature byte count S for claim.json (default: 2752)')
    ap.add_argument('--claim-C', type=int, default=502029,
                    help='Verification cycle bound C for claim.json (default: 502029)')
    ap.add_argument('--claim-A', type=int, default=190832,
                    help='Total algorithm byte size A for claim.json (default: 190832)')
    ap.add_argument('--venue-cert-decl', default='Alias29.U2752.images2752_certificate',
                    help='Fully qualified certificate theorem name for Solution.lean '
                         '(default: Alias29.U2752.images2752_certificate)')
    ap.add_argument('--strict-venue', action='store_true',
                    help='Fail if any required Solution.lean export is missing from packed helpers')
    ap.add_argument('--min-hex-digits', type=int, default=16,
                    help='Minimum hex digits for R3 Base-90 replacement (default: 16)')
    ap.add_argument('--skip-r4', action='store_true')
    ap.add_argument('--skip-r3', action='store_true')
    ap.add_argument('--skip-r1', action='store_true')
    ap.add_argument('--skip-open-compact', action='store_true',
                    help='Skip RS-18 adjacent plain-open compaction post-pass on emitted pack files')
    ap.add_argument('--skip-scope-coalesce', action='store_true',
                    help='Skip v8 R5c scope coalescing and common-open hoisting post-pass')
    ap.add_argument('--skip-group-reorder', action='store_true',
                    help='Skip v8 topology-safe intra-pack (namespace, opens) module reordering')
    ap.add_argument('--skip-lemma-rewrite', action='store_true',
                    help='Skip v7 theorem->lemma rewrite in transitive-Mathlib pack files')
    ap.add_argument('--post-shorten-names', action='store_true',
                    help='Run experimental RS-17 post-pass namespace/theorem name shortening (requires kernel-on rebuild check)')
    ap.add_argument('--summary-json', type=Path, help='Optional JSON summary output path')
    args = ap.parse_args()

    t_start = time.perf_counter()
    src_root = (REPO_ROOT / 'src').resolve()
    out_resolved = args.out_dir.resolve()
    if out_resolved == src_root or out_resolved.is_relative_to(src_root):
        ap.error(f'--out-dir must not lie inside repo src/: {out_resolved}')
    if args.summary_json:
        sum_resolved = args.summary_json.resolve()
        if sum_resolved == src_root or sum_resolved.is_relative_to(src_root):
            ap.error(f'--summary-json must not lie inside repo src/: {sum_resolved}')
    if args.out_dir.exists() and any(args.out_dir.iterdir()):
        ap.error(f'--out-dir {args.out_dir} is not empty')

    effective_roots = list(args.roots)
    effective_root_decls = list(args.root_decls) if args.root_decls else []
    venue_required_decls: list[str] = []
    if args.emit_venue:
        if 'Images2752' not in effective_roots:
            effective_roots.append('Images2752')
        cert_short = args.venue_cert_decl.split('.')[-1]
        venue_required_decls = [
            'images2752', 'images2752_signature', 'images2752_bytes', cert_short,
        ]
        for d in venue_required_decls:
            if d not in effective_root_decls:
                effective_root_decls.append(d)

    workdir = Path(tempfile.mkdtemp(prefix='pack2752_'))
    metrics = {
        'git_ref': args.git_ref,
        'roots': effective_roots,
        'root_decls': effective_root_decls,
        'mode': args.mode,
        'emit_venue': args.emit_venue,
        'stages': {},
    }

    try:
        # ── Stage 1: R4 (decl-tree shake) ──────────────────────────────────────
        stage_r4 = workdir / 'stage_r4'
        stage_r4.mkdir()
        t0 = time.perf_counter()
        cmd = [
            sys.executable, '-I', '-B', str(REPO_ROOT / 'tools' / 'decl_shake.py'),
            '--roots', *effective_roots,
            '--out-dir', str(stage_r4),
            '--json',
        ]
        if args.git_ref:
            cmd += ['--git-ref', args.git_ref]
        else:
            cmd += ['--src-dir', str(args.src_dir)]
        if effective_root_decls and not args.skip_r4:
            cmd += ['--root-decls', *effective_root_decls]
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
            frozen_syms = set(args.root_decls) | set(args.check_decl.split('.')) | {
                'images2752', 'images2752_signature', 'images2752_bytes',
                'images2752_certificate', 'images2752_certificate_of_inputs',
                'images2752_certificate_of_average',
                'installed_completeness', 'sub_completeness', 'decodeNat',
            } | set(args.venue_cert_decl.split('.'))
            r1_frozen_mods = {'Base85Codec2752'} | {m for m in file_texts if m.startswith('ShrincsGolf')}
            rename_map = r1.collect_rename_map(file_texts, frozen_syms, r1_frozen_mods)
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
        bodies, imports = load_stage_sources(stage_r1, effective_roots)
        opt_lines = rp.mode_option_lines(args.mode, venue=(args.mode == 's2'))
        plan, ends = rp.make_plan(
            bodies, imports,
            coarse_ext=True,
            option_bytes=0,
            no_instance_split=True,
        )
        groups = dict(enumerate(plan))
        if not getattr(args, 'skip_group_reorder', False):
            def _mod_scope_key(m: str) -> tuple[tuple[str, ...], tuple[bytes, ...]]:
                ns_segs: tuple[str, ...] = ()
                opens: list[bytes] = []
                for ln in bodies[m].splitlines():
                    s = ln.strip()
                    if not s or s.startswith(b'set_option ') or s == b'section' or s == b'noncomputable section':
                        continue
                    if s.startswith(b'namespace ') and not ns_segs:
                        ns_segs = tuple(s[10:].strip().decode('utf-8', 'ignore').split('.'))
                        continue
                    if s.startswith(b'open ') and b' in ' not in s:
                        opens.append(s)
                        continue
                    break
                return (ns_segs, tuple(opens))

            def _common_pref_len(a: tuple, b: tuple) -> int:
                k = 0
                lim = min(len(a), len(b))
                while k < lim and a[k] == b[k]:
                    k += 1
                return k

            for gi, grp in list(groups.items()):
                if len(grp) < 3:
                    continue
                gset = set(grp)
                orig_idx = {m: idx for idx, m in enumerate(grp)}
                in_deg = {m: 0 for m in grp}
                adj: dict[str, list[str]] = {m: [] for m in grp}
                for m in grp:
                    for d in set(imports[m]):
                        if d in gset and d != m:
                            adj[d].append(m)
                            in_deg[m] += 1
                keys = {m: _mod_scope_key(m) for m in grp}
                ready = [m for m in grp if in_deg[m] == 0]
                ordered: list[str] = []
                prev_key: tuple[tuple[str, ...], tuple[bytes, ...]] = ((), ())
                while ready:
                    if not ordered:
                        best = min(ready, key=lambda m: orig_idx[m])
                    else:
                        best = max(
                            ready,
                            key=lambda m: (
                                _common_pref_len(prev_key[0], keys[m][0]),
                                _common_pref_len(prev_key[1], keys[m][1]),
                                -orig_idx[m],
                            ),
                        )
                    ready.remove(best)
                    ordered.append(best)
                    prev_key = keys[best]
                    for nxt in adj[best]:
                        in_deg[nxt] -= 1
                        if in_deg[nxt] == 0:
                            ready.append(nxt)
                if len(ordered) == len(grp):
                    groups[gi] = ordered
        owner = {m: i for i, g in groups.items() for m in g}

        args.out_dir.mkdir(parents=True, exist_ok=True)
        cand_dir = (args.out_dir / 'ShrincsGolfCandidate') if args.emit_venue else args.out_dir
        if args.emit_venue:
            cand_dir.mkdir(parents=True, exist_ok=True)
        mod_prefix = 'ShrincsGolfCandidate.' if args.emit_venue else ''
        digest = hashlib.sha256()
        pack_sizes = {}
        _opt_hb_re = re.compile(rb'^set_option maxHeartbeats (\d+)(?:\s+in)?\s*$')
        _opt_rd_re = re.compile(rb'^set_option maxRecDepth (\d+)(?:\s+in)?\s*$')
        _opt_ex_re = re.compile(rb'^set_option exponentiation\.threshold (\d+)(?:\s+in)?\s*$')
        _opt_drop = {
            b'set_option Elab.async false',
            b'set_option profiler true in',
            b'set_option linter.unusedVariables false',
            b'set_option linter.unusedVariables false in',
            b'set_option linter.constructorNameAsVariable false',
            b'set_option linter.constructorNameAsVariable false in',
            b'set_option linter.unusedSimpArgs false',
            b'set_option linter.unusedSimpArgs false in',
        }
        _scope_dirty_prefixes = (
            b'variable ', b'variables ', b'universe ', b'universes ',
            b'open ', b'set_option ', b'local ', b'scoped ', b'attribute ',
            b'namespace ', b'section', b'noncomputable section', b'end',
        )

        def _parse_member(body_b: bytes, end_b: bytes):
            """Return (ns, opens_tuple, is_noncomp, inner_lines, is_clean) if body+end is a
            balanced single-namespace block, else None."""
            lines = [l for l in (body_b + b'\n' + end_b).splitlines() if l.strip()]
            if len(lines) < 2 or not lines[0].startswith(b'namespace '):
                return None
            ns = lines[0][len(b'namespace '):].strip()
            if not ns or b' ' in ns:
                return None
            if lines[-1].strip() != b'end ' + ns:
                return None
            mid = lines[1:-1]
            # Check optional leading `open ...` and optional `noncomputable section`
            idx = 0
            opens = []
            while idx < len(mid) and mid[idx].startswith(b'open ') and b' in ' not in mid[idx]:
                opens.append(mid[idx])
                idx += 1
            is_noncomp = False
            if idx < len(mid) and mid[idx].strip() == b'noncomputable section':
                if len(mid) > idx + 1 and mid[-1].strip() == b'end':
                    is_noncomp = True
                    inner = mid[idx + 1:-1]
                else:
                    return None
            else:
                inner = mid[idx:]
            # Ensure inner has balanced namespace/section/end (no unclosed scopes)
            depth = 0
            for l in inner:
                if l[:1] in (b' ', b'\t'):
                    continue
                s = l.strip()
                if s.startswith(b'namespace ') or s == b'section' or s.startswith(b'section ') or s == b'noncomputable section':
                    depth += 1
                elif s == b'end' or s.startswith(b'end '):
                    depth -= 1
                    if depth < 0:
                        return None
            if depth != 0:
                return None
            is_clean = not any(
                (l[:1] not in (b' ', b'\t')) and any(l.startswith(p) for p in _scope_dirty_prefixes)
                for l in inner
            )
            return (ns, tuple(opens), is_noncomp, inner, is_clean)

        for i in sorted(groups):
            group = groups[i]
            header = dict.fromkeys(
                (mod_prefix + rp.entry(owner[d])) if d in owner else d
                for m in group for d in imports[m] if owner.get(d) != i
            )
            parts = [('import ' + d + '\n').encode() for d in header]
            if opt_lines:
                parts.extend(opt_lines)
            # R2+: hoist standalone per-member set_option lines to pack top
            max_hb: int | None = None
            max_rd: int | None = None
            max_ex: int | None = None
            lint_flags: set[bytes] = set()
            all_auto_false = True
            hoisted_bodies: list[tuple[str, bytes]] = []
            _decl_head_prefixes = (
                b'def ', b'theorem ', b'lemma ', b'abbrev ', b'instance ', b'instance:',
                b'structure ', b'class ', b'inductive ', b'opaque ', b'private ',
                b'protected ', b'noncomputable ', b'unsafe ', b'partial ',
            )

            def _strip_leading_block_comments(mlines: list[bytes], start_j: int) -> tuple[int, bytes]:
                """Starting at `start_j`, skip whitespace, line comments, and block comments
                (never discarding command text that follows `-/` on the same line)."""
                j = start_j
                n_ml = len(mlines)
                depth = 0
                while j < n_ml:
                    ln = mlines[j]
                    if depth == 0 and ln[:1] in (b' ', b'\t') and ln.strip() and not ln.strip().startswith((b'--', b'/-')):
                        return j, ln
                    i = 0
                    L = len(ln)
                    while i < L:
                        if depth > 0:
                            if ln[i:i + 2] == b'/-':
                                depth += 1
                                i += 2
                            elif ln[i:i + 2] == b'-/':
                                depth -= 1
                                i += 2
                            else:
                                i += 1
                        else:
                            while i < L and ln[i:i + 1] in (b' ', b'\t', b'\r'):
                                i += 1
                            if i >= L or ln[i:i + 2] == b'--':
                                break
                            if ln[i:i + 2] == b'/-':
                                depth = 1
                                i += 2
                            else:
                                return j, ln[i:]
                    j += 1
                return n_ml, b''

            def _wraps_decl(mlines: list[bytes], start_idx: int) -> bool:
                """True iff the command wrapped by `set_option ... in` at `start_idx`
                is a parsed declaration (possibly behind stacked `set_option ... in`,
                `open scoped ... in`, attributes `@[...]`, or comments)."""
                j = start_idx + 1
                n_ml = len(mlines)
                while j < n_ml:
                    j, rest = _strip_leading_block_comments(mlines, j)
                    if j >= n_ml or not rest:
                        return False
                    if rest[:1] in (b' ', b'\t'):
                        return False
                    s = rest.strip()
                    if s.startswith(b'set_option ') and s.endswith(b' in'):
                        j += 1
                        continue
                    if s.startswith(b'open scoped ') and s.endswith(b' in'):
                        j += 1
                        continue
                    if s.startswith(b'@['):
                        rb = s.find(b']')
                        if rb != -1 and s[rb + 1:].strip():
                            s = s[rb + 1:].strip()
                        else:
                            j += 1
                            continue
                    if s == b'noncomputable section':
                        return False
                    return any(s.startswith(p) for p in _decl_head_prefixes)
                return False

            for m in group:
                kept = []
                has_auto_false = False
                mlines = bodies[m].splitlines()
                for li, line in enumerate(mlines):
                    if line[:1] in (b' ', b'\t'):
                        kept.append(line)
                        continue
                    s = line.strip()
                    is_in = s.endswith(b' in')
                    if s in _opt_drop:
                        if is_in and not _wraps_decl(mlines, li):
                            kept.append(line)
                            continue
                        if s.startswith(b'set_option linter.'):
                            lint_flags.add(s[:-3] if is_in else s)
                        continue
                    if s == b'set_option autoImplicit false':
                        has_auto_false = True
                        kept.append(line)
                        continue
                    if mm := _opt_hb_re.match(s):
                        v = int(mm.group(1))
                        # v11: keep `set_option maxHeartbeats 0 in` scoped (never disable pack-wide heartbeat guard)
                        # and only hoist positive `set_option maxHeartbeats N in` when wrapping a parsed declaration.
                        if is_in and (v == 0 or not _wraps_decl(mlines, li)):
                            kept.append(line)
                            continue
                        if v == 0 or max_hb == 0:
                            max_hb = 0
                        else:
                            max_hb = v if max_hb is None else max(max_hb, v)
                        continue
                    if mm := _opt_rd_re.match(s):
                        v = int(mm.group(1))
                        # v13: treat `maxRecDepth 0` like `maxHeartbeats 0` (keep scoped)
                        if is_in and (v == 0 or not _wraps_decl(mlines, li)):
                            kept.append(line)
                            continue
                        if v == 0 or max_rd == 0:
                            max_rd = 0
                        else:
                            max_rd = v if max_rd is None else max(max_rd, v)
                        continue
                    if mm := _opt_ex_re.match(s):
                        if is_in and not _wraps_decl(mlines, li):
                            kept.append(line)
                            continue
                        v = int(mm.group(1))
                        max_ex = v if max_ex is None else max(max_ex, v)
                        continue
                    kept.append(line)
                if not has_auto_false:
                    all_auto_false = False
                hoisted_bodies.append((m, b'\n'.join(kept)))
            if all_auto_false and group:
                parts.append(b'set_option autoImplicit false\n')
                hoisted_bodies = [
                    (m, b'\n'.join(l for l in b.splitlines() if l.strip() != b'set_option autoImplicit false'))
                    for m, b in hoisted_bodies
                ]
            for lf in sorted(lint_flags):
                parts.append(lf + b'\n')
            if max_hb is not None:
                parts.append(f'set_option maxHeartbeats {max_hb}\n'.encode())
            if max_rd is not None:
                parts.append(f'set_option maxRecDepth {max_rd}\n'.encode())
            if max_ex is not None:
                parts.append(f'set_option exponentiation.threshold {max_ex}\n'.encode())

            # R2++: hoist pack-universal absolute `open` lines and `noncomputable section`
            _abs_open_prefixes = (
                b'open scoped Classical',
                b'open _root_.',
                b'open ShrincsGolf',
                b'open Finset',
                b'open OracleComp',
                b'open RiscvZkvm',
            )
            parsed_members = [(m, b, _parse_member(b, ends[m])) for m, b in hoisted_bodies]
            all_parsed = bool(parsed_members) and all(pm is not None for _, _, pm in parsed_members)
            hoisted_abs_opens: list[bytes] = []
            hoisted_noncomp = False
            if all_parsed and len(parsed_members) >= 2:
                # Find absolute open lines present in EVERY member of the pack
                common_opens = set(parsed_members[0][2][1])
                for _, _, pm in parsed_members[1:]:
                    common_opens &= set(pm[1])
                hoisted_abs_opens = [
                    op for op in parsed_members[0][2][1]
                    if op in common_opens and any(op.startswith(p) for p in _abs_open_prefixes)
                ]
                if hoisted_abs_opens:
                    hoist_set = set(hoisted_abs_opens)
                    for op in hoisted_abs_opens:
                        parts.append(op + b'\n')
                    parsed_members = [
                        (m, b, (pm[0], tuple(o for o in pm[1] if o not in hoist_set), pm[2], pm[3], pm[4]))
                        for m, b, pm in parsed_members
                    ]
                if all(pm[2] for _, _, pm in parsed_members):
                    hoisted_noncomp = True
                    parts.append(b'noncomputable section\n')
                    parsed_members = [
                        (m, b, (pm[0], pm[1], False, pm[3], pm[4]))
                        for m, b, pm in parsed_members
                    ]

            # R2+: merge consecutive members sharing namespace (and identical opens when clean)
            idx = 0
            n_mem = len(parsed_members)
            while idx < n_mem:
                m, body_b, pm = parsed_members[idx]
                if pm is None:
                    parts.extend([b'section\n', body_b, b'\n', ends[m], b'end\n'])
                    idx += 1
                    continue
                ns = pm[0]
                j = idx + 1
                while j < n_mem and parsed_members[j][2] is not None and parsed_members[j][2][0] == ns:
                    j += 1
                if j == idx + 1 and not hoisted_abs_opens and not hoisted_noncomp:
                    parts.extend([b'section\n', body_b, b'\n', ends[m], b'end\n'])
                    idx = j
                    continue
                # Emit shared `namespace <ns>` once around the contiguous run [idx..j)
                parts.append(b'namespace ' + ns + b'\n')
                k = idx
                while k < j:
                    _, _, pmk = parsed_members[k]
                    _, opens_k, noncomp_k, inner_k, clean_k = pmk
                    # Try merging consecutive clean members with identical (opens, noncomp)
                    r = k + 1
                    if clean_k:
                        while r < j:
                            _, opens_r, noncomp_r, _, clean_r = parsed_members[r][2]
                            if opens_r == opens_k and noncomp_r == noncomp_k:
                                r += 1
                                if not clean_r:
                                    break
                            else:
                                break
                    parts.append(b'section\n')
                    for op in opens_k:
                        parts.append(op + b'\n')
                    if noncomp_k:
                        parts.append(b'noncomputable section\n')
                    for t in range(k, r):
                        t_inner = parsed_members[t][2][3]
                        if t_inner:
                            parts.append(b'\n'.join(t_inner) + b'\n')
                    if noncomp_k:
                        parts.append(b'end\n')
                    parts.append(b'end\n')
                    k = r
                parts.append(b'end ' + ns + b'\n')
                idx = j
            if hoisted_noncomp:
                parts.append(b'end\n')
            data = b''.join(parts)
            if len(data) > LIMIT_FILE:
                raise ValueError(f'{rp.entry(i)} exceeds 8 MiB: {len(data):,} B')
            fn = rp.entry(i) + '.lean'
            rel_fn = ('ShrincsGolfCandidate/' + fn) if args.emit_venue else fn
            (cand_dir / fn).write_bytes(data)
            pack_sizes[rel_fn] = len(data)
            digest.update((hashlib.sha256(data).hexdigest() + '  ' + rel_fn + '\n').encode())

        root_entries = list(dict.fromkeys(
            (mod_prefix + rp.entry(owner[r])) for r in effective_roots if r in owner
        ))
        if args.emit_venue:
            claim_obj = {
                'S': args.claim_S,
                'C': args.claim_C,
                'A': args.claim_A,
                'layout': {
                    'message': 48,
                    'secret_key': 0,
                    'public_key': 32,
                    'signature': 80,
                },
            }
            claim_bytes = (json.dumps(claim_obj, sort_keys=True, separators=(',', ':')) + '\n').encode('utf-8')
            if len(claim_bytes) > 512:
                raise ValueError(f'claim.json exceeds 512 bytes: {len(claim_bytes)} B')
            (args.out_dir / 'claim.json').write_bytes(claim_bytes)
            pack_sizes['claim.json'] = len(claim_bytes)
            digest.update((hashlib.sha256(claim_bytes).hexdigest() + '  claim.json\n').encode())

            sol_lines = ['import ShrincsGolf']
            for re_mod in root_entries:
                sol_lines.append(f'import {re_mod}')
            sol_lines.extend([
                'namespace ShrincsGolf.Challenge',
                'def submission : ShrincsGolf.Submission := Alias29.U2752.images2752',
                f'theorem signature_bytes : submission.sizes.signature = {args.claim_S} :=',
                '  Alias29.U2752.images2752_signature',
                'theorem layout_offsets : submission.layout =',
                '    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl',
                'theorem algorithm_bytes :',
                '    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +',
                f'    (submission.image .verify).byteSize = {args.claim_A} :=',
                '  Alias29.U2752.images2752_bytes',
                f'theorem certificate : ShrincsGolf.Certificate submission {args.claim_C} :=',
                f'  {args.venue_cert_decl}',
                'end ShrincsGolf.Challenge',
                '',
            ])
            sol_bytes = '\n'.join(sol_lines).encode('utf-8')
            (args.out_dir / 'Solution.lean').write_bytes(sol_bytes)
            pack_sizes['Solution.lean'] = len(sol_bytes)
            digest.update((hashlib.sha256(sol_bytes).hexdigest() + '  Solution.lean\n').encode())

            packed_files = len(pack_sizes)
            # Count all materialized files + ShrincsGolfCandidate/ directory
            packed_entries = packed_files + 1

            # Textual presence check (not a Lean build/type check) for public Solution.lean exports
            decl_pat = re.compile(
                r'^\s*(?:(?:protected|noncomputable|unsafe|partial)\s+)*'
                r'(?:def|theorem|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_\'.]*)\b',
                re.M,
            )
            emitted_decls: set[str] = set()
            for p_lean in cand_dir.glob('*.lean'):
                for m_d in decl_pat.finditer(p_lean.read_text(encoding='utf-8')):
                    nm = m_d.group(1)
                    emitted_decls.add(nm)
                    emitted_decls.add(nm.split('.')[-1])
            venue_missing = [d for d in venue_required_decls if d not in emitted_decls]
            if venue_missing:
                msg = (
                    f'[venue diagnostic] Staging layout emitted, but Solution.lean references '
                    f'missing helper export(s): {", ".join(venue_missing)} '
                    f'(tree is NOT buildable until these declarations exist in the closure).'
                )
                print(msg, file=sys.stderr)
                if args.strict_venue:
                    raise RuntimeError(msg)
        else:
            venue_missing = []
            # Emit Pack2752Check.lean probe for VM verification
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
            'venue_exports_missing': venue_missing,
            'venue_exports_present_textual': (len(venue_missing) == 0) if args.emit_venue else None,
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

        # v8 R5c: tokenizer-guarded scope coalescing + common-open hoisting (run BEFORE R5 open-compact)
        if not getattr(args, 'skip_scope_coalesce', False):
            import PackScopeCoalesceR5c as PSC
            PSC.self_check()
            t_r5c = time.perf_counter()
            pack_dir = (args.out_dir / 'ShrincsGolfCandidate') if args.emit_venue else args.out_dir
            r5c_before = r5c_after = r5c_changed = 0
            for pf in sorted(pack_dir.glob('*.lean')):
                src_txt = pf.read_text(encoding='utf-8')
                b0 = len(src_txt.encode('utf-8'))
                r5c_before += b0
                new_txt, sav = PSC.coalesce(src_txt)
                if sav > 0:
                    pf.write_text(new_txt, encoding='utf-8')
                    r5c_after += b0 - sav
                    r5c_changed += 1
                else:
                    r5c_after += b0
            r5c_dt = time.perf_counter() - t_r5c
            metrics['stages']['r5c_scope_coalesce'] = {
                'bytes_before': r5c_before,
                'bytes_after': r5c_after,
                'delta_bytes': r5c_after - r5c_before,
                'files_changed': r5c_changed,
                'elapsed_s': round(r5c_dt, 2),
            }
            print(f"[R5c scope]     {r5c_before:,} -> {r5c_after:,} B (delta {r5c_after - r5c_before:+,} B, {r5c_changed:,} files) in {r5c_dt:.1f}s", flush=True)

        # RS-18: adjacent plain-open compaction on emitted pack files (100%-sound, tokenizer-guarded)
        if not args.skip_open_compact:
            import PackAdjacentOpensR5 as PAO
            PAO.self_check()
            t_r5 = time.perf_counter()
            pack_dir = (args.out_dir / 'ShrincsGolfCandidate') if args.emit_venue else args.out_dir
            r5_before = r5_after = r5_merged = 0
            for pf in sorted(pack_dir.glob('*.lean')):
                src_txt = pf.read_text(encoding='utf-8')
                r5_before += len(src_txt.encode('utf-8'))
                comp_txt, n_m = PAO.compact(src_txt)
                if n_m > 0:
                    pf.write_text(comp_txt, encoding='utf-8')
                r5_after += len(comp_txt.encode('utf-8'))
                r5_merged += n_m
            r5_dt = time.perf_counter() - t_r5
            metrics['stages']['r5_open_compact'] = {
                'bytes_before': r5_before,
                'bytes_after': r5_after,
                'delta_bytes': r5_after - r5_before,
                'merges': r5_merged,
                'elapsed_s': round(r5_dt, 2),
            }
            print(f"[R5 open-cmp]   {r5_before:,} -> {r5_after:,} B (delta {r5_after - r5_before:+,} B, {r5_merged:,} merges) in {r5_dt:.1f}s", flush=True)

        # R5b (v7): rewrite line-leading `theorem` -> `lemma` in pack files that transitively import `Mathlib`
        if not getattr(args, 'skip_lemma_rewrite', False):
            import MinSyntaxR1 as MS1
            t_r5b = time.perf_counter()
            pack_dir = (args.out_dir / 'ShrincsGolfCandidate') if args.emit_venue else args.out_dir
            pfiles = sorted(pack_dir.glob('*.lean'))
            # Build transitive import graph over pack files to find which transitively import `Mathlib`
            imp_map: dict[str, set[str]] = {}
            has_mathlib: set[str] = set()
            for pf in pfiles:
                stem = pf.stem
                imps: set[str] = set()
                for ln in pf.read_text(encoding='utf-8').splitlines():
                    if ln.startswith('import '):
                        for tok in ln.split()[1:]:
                            if tok == 'Mathlib' or tok.startswith('Mathlib.Tactic.Lemma'):
                                has_mathlib.add(stem)
                            elif tok.startswith('ShrincsGolfCandidate.'):
                                imps.add(tok.split('.', 1)[1])
                            else:
                                imps.add(tok)
                    elif ln and not ln.startswith('--') and not ln.startswith('/-'):
                        break
                imp_map[stem] = imps
            changed = True
            while changed:
                changed = False
                for stem, imps in imp_map.items():
                    if stem not in has_mathlib and any(i in has_mathlib for i in imps):
                        has_mathlib.add(stem)
                        changed = True

            r5b_before = r5b_after = r5b_count = 0
            MODS = frozenset({'private', 'protected', 'noncomputable'})
            KEEP_THEOREM = (
                set(effective_root_decls)
                | set(args.check_decl.split('.'))
                | set(args.venue_cert_decl.split('.'))
                | {
                    'certificate_reduced', 'images2752_certificate',
                    'images2752_certificate_of_inputs', 'images2752_certificate_of_average',
                    'images2752_signature', 'images2752_bytes',
                }
            )
            for pf in pfiles:
                src_txt = pf.read_text(encoding='utf-8')
                b0 = len(src_txt.encode('utf-8'))
                r5b_before += b0
                if pf.stem not in has_mathlib:
                    r5b_after += b0
                    continue
                toks = MS1.tokenize_lean(src_txt)
                out_toks = []
                at_line_head = True
                in_attr = 0
                replaced = 0
                ntoks = len(toks)
                for ti, (tk, tv) in enumerate(toks):
                    if tk == 'nl':
                        at_line_head = True
                        in_attr = 0
                        out_toks.append(tv)
                        continue
                    if at_line_head:
                        if tk == 'ws' or tk == 'comment':
                            out_toks.append(tv)
                            continue
                        if tk == 'op' and tv == '@':
                            in_attr = 1
                            out_toks.append(tv)
                            continue
                        if in_attr > 0:
                            if tk == 'op' and tv == '[':
                                in_attr += 1
                            elif tk == 'op' and tv == ']':
                                in_attr -= 1
                                if in_attr == 1:
                                    in_attr = 0
                            out_toks.append(tv)
                            continue
                        if tk == 'ident' and tv in MODS:
                            out_toks.append(tv)
                            continue
                        if tk == 'ident' and tv == 'theorem':
                            # Preserve `theorem` on root/certificate declarations (R6 root-matcher compatibility)
                            nxt_name = None
                            for tj in range(ti + 1, min(ntoks, ti + 8)):
                                if toks[tj][0] in ('ws', 'comment'):
                                    continue
                                if toks[tj][0] == 'ident':
                                    nxt_name = toks[tj][1]
                                break
                            if nxt_name in KEEP_THEOREM:
                                out_toks.append(tv)
                            else:
                                out_toks.append('lemma')
                                replaced += 1
                            at_line_head = False
                            continue
                        at_line_head = False
                    out_toks.append(tv)
                if replaced > 0:
                    new_txt = ''.join(out_toks)
                    pf.write_text(new_txt, encoding='utf-8')
                    r5b_after += len(new_txt.encode('utf-8'))
                    r5b_count += replaced
                else:
                    r5b_after += b0
            r5b_dt = time.perf_counter() - t_r5b
            metrics['stages']['r5b_lemma_rewrite'] = {
                'mathlib_pack_files': len(has_mathlib),
                'bytes_before': r5b_before,
                'bytes_after': r5b_after,
                'delta_bytes': r5b_after - r5b_before,
                'rewrites': r5b_count,
                'elapsed_s': round(r5b_dt, 2),
            }
            print(f"[R5b lemma]     {r5b_before:,} -> {r5b_after:,} B (delta {r5b_after - r5b_before:+,} B, {r5b_count:,} rewrites in {len(has_mathlib)}/{len(pfiles)} Mathlib packs) in {r5b_dt:.1f}s", flush=True)

        # RS-17 (opt-in): experimental post-pass namespace/theorem shortening preserving root statement
        if args.post_shorten_names:
            t_r6 = time.perf_counter()
            tmp_r6 = args.out_dir.parent / (args.out_dir.name + '_r6tmp')
            if tmp_r6.exists():
                shutil.rmtree(tmp_r6)
            r6_script = REPO_ROOT / 'generators' / 'PostShortenNamesR6.py'
            subprocess.run([sys.executable, '-IB', str(r6_script), str(REPO_ROOT),
                            str(args.out_dir), str(tmp_r6)], check=True)
            shutil.rmtree(args.out_dir)
            tmp_r6.rename(args.out_dir)
            r6_bytes = sum(p.stat().st_size for p in args.out_dir.rglob('*') if p.is_file())
            r6_dt = time.perf_counter() - t_r6
            metrics['stages']['r6_post_names'] = {
                'packed_bytes': r6_bytes,
                'packed_MiB': round(r6_bytes / 1048576, 3),
                'elapsed_s': round(r6_dt, 2),
            }
            print(f"[R6 post-names] {r6_bytes:,}/{LIMIT_BYTES:,} B ({r6_bytes/1048576:.3f}/32.000 MiB) in {r6_dt:.1f}s", flush=True)

        if args.summary_json:
            args.summary_json.parent.mkdir(parents=True, exist_ok=True)
            args.summary_json.write_text(json.dumps(metrics, indent=2) + '\n', encoding='utf-8')
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


if __name__ == '__main__':
    main()
