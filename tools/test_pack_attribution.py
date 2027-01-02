"""Check the packed byte partition without running Lean or the full packer."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from pack2752 import SourcePart, source_ranges
from pack_attribution import attribute, classify_body


class PackAttributionTest(unittest.TestCase):
    def test_literal_and_tactic_spans_do_not_overlap(self):
        table = b'[' + b','.join(str(i).encode() for i in range(16)) + b']'
        call = b'(Uniform2752.Base85.decodeNat "012345")'
        block = (b'shrincs_block witness := f 123456789012345\n'
                 b'shrincs_block second := g 1\n')
        original = b'def caption := "1234567890123456789"\n'
        payload = table + b'\n' + call + b'\n' + block + original
        self.assertEqual(classify_body(payload), {
            'Data literals': len(table) + 6,
            'Packer overhead': len(call) - 6,
            'Tactic closure and calls': len(block),
            'Proofs and definitions': len(original) + 2,
        })

    def test_import_scope_and_byte_coverage(self):
        with TemporaryDirectory() as directory:
            submission = Path(directory)
            name = 'ShrincsGolfCandidate/Part.lean'
            (submission / name).parent.mkdir()
            fixed = {'Solution.lean': b'import ShrincsGolf\n', 'claim.json': b'{}\n'}
            for path, data in fixed.items():
                (submission / path).write_bytes(data)

            header = b'import ShrincsGolf\n'
            table = b'0x1234567890abcdef'
            tactic = b'def code := 1\n'
            parts = [header, SourcePart(table, 'Values'), SourcePart(tactic, 'Tactic')]
            (submission / name).write_bytes(b''.join(parts))
            source_map = {
                'imports': {'Security': ['Values'], 'Complete': ['Values', 'Tactic'],
                            'Values': [], 'Tactic': []},
                'ranges': {name: source_ranges(parts)},
                'packed_bytes': len(b''.join(parts)) + sum(map(len, fixed.values())),
            }
            matrix, ledger, _ = attribute(submission, source_map, 'Security', 'Complete', 'Tactic')
            self.assertEqual(matrix['Shared', 'Data literals'], len(table))
            self.assertEqual(matrix['Shared', 'Packer overhead'], len(header))
            self.assertEqual(matrix['Completeness only', 'Tactic closure and calls'], len(tactic))
            self.assertEqual(sum(ledger.values()), source_map['packed_bytes'])

            source_map['ranges'][name].pop()
            with self.assertRaisesRegex(ValueError, 'incomplete source map'):
                attribute(submission, source_map, 'Security', 'Complete', 'Tactic')
