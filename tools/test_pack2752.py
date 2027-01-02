"""Replay a small pack with different Python hash seeds."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parent.parent


class PackDeterminismTest(unittest.TestCase):
    def test_three_module_pack_is_stable(self):
        with TemporaryDirectory(prefix='pack2752-fixture-') as directory:
            fixture = Path(directory)
            self.populate(fixture)
            self.git(fixture, 'init', '-q', '--template=')
            self.git(fixture, 'add', 'src/Images2752.lean', 'src/Data.lean', 'src/Root.lean')
            self.git(fixture, '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.test',
                     '-c', 'commit.gpgSign=false', 'commit', '-qm', 'Pack fixture')

            first_digest, first_files = self.pack(fixture, seed=1, write_source_map=False)
            second_digest, second_files = self.pack(fixture, seed=2, write_source_map=True)
            self.assertEqual(first_digest, second_digest)
            self.assertEqual(first_files, second_files)
            self.assertIn('Solution.lean', second_files)
            self.assertIn('claim.json', second_files)
            self.assertEqual(len(second_digest), 64)

    def populate(self, fixture):
        paths = ('tools/pack2752.py', 'tools/decl_shake.py', 'generators/Base85PackR3.py',
                 'generators/MinSyntaxR1.py', 'generators/ReaderPack41.py', 'src/Base85Codec2752.lean')
        for rel in paths:
            target = fixture / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, target)
        for module, source in {
            'Images2752': 'def images2752 := 0\ntheorem images2752_signature : True := trivial\n'
                          'theorem images2752_bytes : True := trivial\n',
            'Data': ('def alpha100 : Nat := 7\ndef beta_100 : Nat := 9\n'
                     f'def payload : Nat := 0x{"1234567890abcdef" * 12}\n'),
            'Root': 'import Images2752\nimport Data\n'
                    'def result : Nat := images2752 + alpha100 + beta_100 + payload\n',
        }.items():
            (fixture / 'src' / f'{module}.lean').write_text(source, encoding='utf-8')

    def git(self, fixture, *args):
        subprocess.run(['git', *args], cwd=fixture, check=True, capture_output=True,
                       env={**os.environ, 'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_NOSYSTEM': '1'})

    def pack(self, fixture, seed, write_source_map):
        output = fixture / f'submission-{seed}'
        summary = fixture / f'pack-{seed}.json'
        args = [sys.executable, '-B', 'tools/pack2752.py', '--git-ref', 'HEAD',
                '--roots', 'Root', '--root-decls', 'result', '--mode', 'none',
                '--emit-venue', '--out-dir', str(output), '--summary-json', str(summary)]
        if write_source_map:
            args.extend(('--source-map', str(fixture / 'source-map.json')))
        subprocess.run(args, cwd=fixture, check=True, capture_output=True,
                       env={**os.environ, 'PYTHONHASHSEED': str(seed)})
        report = json.loads(summary.read_text(encoding='utf-8'))
        self.assertGreater(report['stages']['r1_minsyntax']['symbols_renamed'], 1)
        self.assertGreater(report['stages']['r3_base85']['hex_literals_replaced'], 0)
        files = {p.relative_to(output).as_posix(): p.read_bytes() for p in output.rglob('*') if p.is_file()}
        return report['stages']['r2_pack']['sha256'], files
