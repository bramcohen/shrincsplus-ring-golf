"""Exercise paid retries in a temporary test build of the 2,752-byte signer.

The added instructions decline completed owner walks before opening. They
do not alter HASH or the visit limit. Use only public regression inputs.
"""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_images2752 import fixture
# check_signer_2752 also puts the generator directory on the module path.
from check_signer_2752 import check_owner_menus, check_retained_marks, reference_pack
import sign_image_2752 as signer


class RetryAsm(signer.Asm):
    """Insert a rejection only at the common opening entry."""
    def __init__(self, first_allowed):
        super().__init__()
        self.first_allowed = first_allowed

    def label(self, name):
        super().label(name)
        if name == 'opening' and self.first_allowed > 1:
            # The next instruction overwrites x6. No other register changes.
            self.ld(6, 2, signer.PAID)
            self.sltiu(6, 6, self.first_allowed)
            self.beq(6, 0, 'allow_opening')
            self.jump('retry')
            super().label('allow_opening')


def code(first_allowed):
    a = RetryAsm(first_allowed)
    signer.startup(a)
    signer.attached(a)
    signer.shared(a)
    signer.ring(a)
    signer.menu(a)
    signer.owners(a)
    words = a.finish()
    if first_allowed > 1:
        assert a.labels['allow_opening'] == a.labels['opening'] + 16
    return struct.pack(f'<{len(words)}I', *words)


# Salt counters and signature digests from the same forced-retry test
# on the original eager signer in PR 183, before either cache was added.
CASES = [
    (0, 2, 250812, '505c6ef42e35339e5dbda56aa7578620ebc77a7f4165084e450e43f5a43078e2'),
    (1, 2, 99565, '3ea5a21307a22813d53a164330af94b2f3ba720ce7faef2c4a0155618c754e89'),
    (16, 2, 7823, '1b9976410e0d4fc410794e2d48760405434dce66b34f2a48d77e536ab6360a2f'),
    (17, 2, 225744, '1fe7ff1646d1b9e89ee33bcdeb875b64fa83b0688293dca9c86d4ba5130fc8be'),
    (0, 3, 263732, '4dc461cc7d7b552d924fde018d0723e2c15c2099731471f510a86afef48adef6'),
    (0, 26, 1840625, '410cd5e6de735dd34fa771519e8b01c990786251783b88d91268c48085dd4b16'),
    (0, 27, 1840625, None),
]


def check(runner, images, case, first_allowed, salts, digest):
    key, msg = fixture(case)

    def run(kind, binary, *args, reason='success'):
        row = json.loads(subprocess.check_output(
            [runner, kind, binary, images / (kind + '.data'), *args]))
        assert row['reason'] == reason and row['cycles'] < 2**36, row
        return row

    with TemporaryDirectory() as tmp:
        binary, pk, sig, ram = (Path(tmp) / f for f in ('test.bin', 'pk', 'sig', 'ram'))
        binary.write_bytes(code(first_allowed))
        run('keygen', images / 'keygen.bin', '--secret', key.hex(), '--out', pk)
        result = run('sign', binary, '--secret', key.hex(), '--message', msg.hex(),
                     '--out', sig, '--dump', ram,
                     reason='success' if digest else 'halt-nonzero')
        data = ram.read_bytes()
        assert len(data) == 2**24

        def word(address, size=8):
            return int.from_bytes(data[address:address + size], 'little')

        visits = word(signer.STATE + signer.PAID)
        assert visits == min(first_allowed, 26)
        assert word(signer.STATE + signer.COUNTER) == salts
        if digest is None:
            assert not sig.exists()
        else:
            signature = sig.read_bytes()
            assert len(signature) == 2752 and sha256(signature).hexdigest() == digest
            fields = [word(signer.field(i), 24) for i in range(180)]
            assert reference_pack(word(signer.STATE + signer.PROFILE), fields) == signature
            check_retained_marks(word, fields)
            check_owner_menus(word)
            verify = run('verify', images / 'verify.bin', '--message', msg.hex(),
                         '--pk', '@' + str(pk), '--signature', '@' + str(sig))
            assert verify['compressions'] == 2257 and verify['cycles'] <= 550400
        print(f"case {case}, first allowed {first_allowed}, visits {visits}, "
              f"salts {salts}, {result['reason']}", flush=True)


def check_history(runner, images):
    """Enter the real coordinates call with a zero digest and one blocked
    history entry. Capture the registers on the next scan, before HASH.
    """
    words, _, labels = signer.build()
    binary = (images / 'sign.bin').read_bytes()
    assert binary == struct.pack(f'<{len(words)}I', *words)
    scan = labels['scan'] - signer.PC
    stop = signer.Asm()
    stop.li(5, signer.HALT)
    stop.li(10, 0)
    stop.emit(signer.HASH)
    for blocked in (signer.BLOCK3, signer.BLOCK2):
        start = signer.Asm()
        start.li(2, signer.STATE)
        # Give the unsaved target temporaries distinct nonzero values.
        for reg in (13, 14, 15, 24):
            start.li(reg, reg)
        start.li(25, 7)
        start.li(26, 1 << 25)
        for r, value in enumerate((10782720, 223142400, 256*745*960), 28):
            start.li(r, value)
        # The all-zero digest at 4160 selects row zero and slot zero.
        start.li(6, blocked)
        start.li(7, 1)
        start.sd(7, 6)
        start.labels['marked'] = labels['marked'] - signer.PC
        start.jump('marked')
        assert start.pc < scan
        test = bytearray(binary)
        for pos, patch in [(0, start.finish()), (scan, stop.finish())]:
            struct.pack_into(f'<{len(patch)}I', test, pos, *patch)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'history.bin'
            path.write_bytes(test)
            result = json.loads(subprocess.check_output(
                [runner, 'sign', path, images / 'sign.data', '--regs']))
        regs = result['regs']
        assert result['reason'] == 'success' and result['compressions'] == 0, result
        assert regs[12:14] == [0, 0] and regs[18] == signer.BLOCK3, regs
        if blocked == signer.BLOCK2:
            assert regs[19:21] == [signer.BLOCK2, 1], regs
        assert regs[25:27] == [8, 1 << 25], regs
        assert regs[28:31] == [10782720, 223142400, 256*745*960], regs
    print('both history skips restore the target constants and advance one salt', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('runner', type=Path)
    parser.add_argument('images', type=Path, help='directory from export_images2752.lean')
    parser.add_argument('--full', action='store_true',
                        help='also cover three other inputs, visit 3, visit 26 and exhaustion')
    args = parser.parse_args()
    if not __debug__:
        parser.error('this test requires Python assertions')
    assert code(1) == (args.images / 'sign.bin').read_bytes()
    assert signer.data() == (args.images / 'sign.data').read_bytes()
    check_history(args.runner.resolve(), args.images)
    for case in CASES if args.full else CASES[:1]:
        check(args.runner.resolve(), args.images, *case)


if __name__ == '__main__':
    main()
