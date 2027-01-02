#!/usr/bin/env python3
"""Regression tests for pack2752 v17 (RA-68, neon-2 audit, astra-w22, and #689)."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'generators'))
sys.path.insert(0, str(ROOT / 'tools'))

import Base85PackR3 as r3
import MinSyntaxR1 as r1
import decl_shake


class TestPack2752V17(unittest.TestCase):
    # ── RA-68 #1: '%' / eval% macro hijack ───────────────────────────────────
    def test_no_eval_percent_hijack(self):
        out1 = r1.minify_source('def f (eval : Nat) : Nat := eval % 256\n', {})
        self.assertNotIn('eval%', out1)
        self.assertIn('eval % 256', out1)

        out2 = r1.minify_source('def g (x : S) : Nat := x.eval % 256\n', {})
        self.assertNotIn('eval%', out2)
        self.assertIn('x.eval % 256', out2)

        out3 = r1.minify_source('def h : Nat := eval% (1 + 2)\n', {})
        self.assertIn('eval% (1+2)', out3)

    # ── RA-68 #2: Base85PackR3 pure-Nat decl anchoring & unsafe contexts ────
    def test_r3_unanchored_nat_to_fin_or_custom(self):
        src1 = 'import Foo\ndef foo : Nat → Fin 0x20000000000000000 := fun _ => 0x1234567890abcdef12\n'
        out1, cnt1, _ = r3.pack_hex_literals(src1, min_hex_digits=16)
        self.assertEqual(cnt1, 0)
        self.assertEqual(out1, src1)

        src2 = 'import Foo\ndef data : ℕ → Data := fun _ => ⟨0x1234567890abcdef12⟩\n'
        out2, cnt2, _ = r3.pack_hex_literals(src2, min_hex_digits=16)
        self.assertEqual(cnt2, 0)
        self.assertEqual(out2, src2)

    def test_r3_fin_let_inside_nat_def(self):
        src = (
            'import Foo\n'
            'def qux : Nat :=\n'
            '  let x : Fin 0x20000000000000000 := 0x1234567890abcdef12\n'
            '  x.val\n'
        )
        out, cnt, _ = r3.pack_hex_literals(src, min_hex_digits=16)
        self.assertEqual(cnt, 0)
        self.assertEqual(out, src)

    def test_r3_indented_non_nat_decl(self):
        src = (
            'namespace N\n'
            'def okNat : Nat := 1\n'
            '  def indWord : CustomWord := 0x1234567890abcdef12\n'
            'end N\n'
        )
        out, cnt, _ = r3.pack_hex_literals(src, min_hex_digits=16)
        self.assertEqual(cnt, 0)
        self.assertEqual(out, src)

    def test_r3_pure_nat_at_offset_zero_still_packs(self):
        src = 'def ok : Nat := 0x1234567890abcdef12345678\n'
        out, cnt, sav = r3.pack_hex_literals(src, min_hex_digits=16)
        self.assertEqual(cnt, 1)
        self.assertGreater(sav, 0)
        self.assertIn('q_ "', out)

    def test_r3_leanscan_literal_splitting(self):
        self.assertEqual(r3._format_safe_str('abcIO.def'), '("abcI"++"O.def")')
        self.assertEqual(r3._format_safe_str('clean123'), '"clean123"')

    # ── RA-68 #3 (#689): record align, token joins, keywords, open in ────────
    def test_multiline_record_alignment(self):
        src = (
            'def packedPair (n : Nat) : PairFields :=\n'
            '  { left := n\n'
            '    right := n + 1 }\n\n'
            'def updatedPair (p : PairFields) : PairFields :=\n'
            '  { p with left := 1\n'
            '           right := 2 }\n'
        )
        out = r1.minify_source(src, {})
        self.assertIn(' { left:=n\n   right:=n+1 }', out)
        self.assertIn(' { p with left:=1\n          right:=2 }', out)

    def test_token_join_boundaries(self):
        for expr, boundary in (
            ('0 ≤ s', '≤ s'),
            ('0 ≤ if', '≤ if'),
            ('f ℕ + 1', 'ℕ +'),
            ('A → g', '→ g'),
            ('A → [', '→ ['),
            ('Type * x', 'Type *'),
        ):
            self.assertIn(boundary, r1.minify_source(expr, {}))
        for op, val in (
            ('→', 'A[i]'),
            ('→', 'Coe'),
            ('→', 'qᵢ'),
            ('→', 'SL[x]'),
            ('=', 'o[x]'),
            ('=', 'O[x]'),
        ):
            self.assertIn(op + ' ' + val, r1.minify_source('x ' + op + ' ' + val, {}))
        for expr in ('x → Set', 'x → List', 'x = out', 'x → b', '0 ≤ x + 1'):
            self.assertEqual(r1.minify_source(expr, {}).strip(), expr.replace(' ', ''))

    def test_reserved_short_tokens_and_io_free(self):
        ns_names = [n for _, n in zip(range(1000), r1.short_ns_gen(set()))]
        id_names = [n for _, n in zip(range(2000), r1.short_name_gen(set()))]
        for bad in ('GL', 'IO', 'bif', 'mut', 'to'):
            self.assertNotIn(bad, ns_names)
            self.assertNotIn(bad, id_names)
        self.assertFalse(any('IO' in n for n in ns_names + id_names))

    def test_bullet_indent_and_space_preserved(self):
        src = (
            'theorem t (a b : Nat) (h : a = b) : a = b ∧ b = a := by\n'
            '  constructor\n'
            '  · have h1 : a = b :=\n'
            '     by exact h\n'
            '    exact h1\n'
            '  · exact h.symm\n'
        )
        out = r1.minify_source(src, {})
        self.assertIn(' · have h1:a=b:=\n    by exact h\n   exact h1\n', out)

    def test_decl_shake_open_in_dead_ns(self):
        import subprocess
        with tempfile.TemporaryDirectory() as td:
            src_dir = Path(td) / 'src'
            out_dir = Path(td) / 'out'
            src_dir.mkdir()
            (src_dir / 'DeadNs.lean').write_text('namespace DeadNs\ndef unused : Nat := 1\nend DeadNs\n')
            (src_dir / 'Root.lean').write_text(
                'import DeadNs\n'
                'open DeadNs in\n'
                'def keep : Nat := 42\n'
            )
            subprocess.run(
                [sys.executable, '-B', str(ROOT / 'tools' / 'decl_shake.py'),
                 '--src-dir', str(src_dir), '--roots', 'Root',
                 '--root-decls', 'keep', '--out-dir', str(out_dir)],
                check=True, capture_output=True, text=True,
            )
            root_out = (out_dir / 'src' / 'Root.lean').read_text() if (out_dir / 'src' / 'Root.lean').is_file() else (out_dir / 'Root.lean').read_text()
            self.assertNotIn('open in', root_out)
            self.assertNotIn('open DeadNs', root_out)
            self.assertIn('def keep', root_out)


if __name__ == '__main__':
    unittest.main()
