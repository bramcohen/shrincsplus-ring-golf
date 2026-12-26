"""Check all loads of the 2,752 signer menu and the path-specific opening.

Read the public SignImage2752.lean on stdin. The tests use artificial row-two
endpoints, menu calls and cut choices. They do not use a signing key.
"""

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLowerInputs as lower
from Uniform2754WorkerThreeRingTrace import ld, sd
from Uniform2754WorkerThreeSignerSlots import Image, STATE


def inventory(vm):
    """Match all load instructions, including both bodies and the restores."""

    def ops(a, b, code):
        return {
            pc: w
            for pc in range(a, b, 4)
            if (w := vm.ops[(pc - 4096) // 4]) & 127 == code
        }

    menu = ops(0x6DA8, 0x7164, 3)
    opening = ops(0x73B0, 0x744C, 3)
    expected = {
        0x6E00: ld(8, 25, 0, 4),
        0x6E28: ld(6, 31, 56),
        0x6E54: ld(24, 8, 0, 4),
        0x6E78: ld(7, 22, 56),
        0x6EBC: ld(24, 8, 1, 4),
        0x6EE0: ld(7, 22, 56),
        0x6F24: ld(6, 31, 48, 6),
        0x6F28: ld(7, 31, 52, 6),
        0x6F78: ld(6, 20, 16, 6),
        0x6F7C: ld(7, 20, 20, 6),
    }
    for pc, r in ((0x6E30, 6), (0x6F60, 7), (0x6FF0, 6)):
        expected[pc] = ld(r, 2, (4320 - STATE) % 4096)
    for pc, i in ((0x6E88, 1), (0x6EF0, 1), (0x6F30, 0)):
        expected[pc] = ld(23, 2, (5120 + i - STATE) % 4096, 4)
    for i, r in enumerate((1, 3, 4, 6, 7, 8, 9, 28, 29, 30, 31)):
        expected[0x6FF8 + 4 * i] = ld(r, 2, 88 + 8 * i)
    for start in (0x6F80, 0x7034):
        for i in range(6):
            expected[start + 4 * i] = ld(13 + i, 6 + i // 3, 8 * (i % 3))
    for start, last in ((0x6FC0, 15), (0x70A8, 6), (0x7114, 6)):
        for i, r in enumerate((13, 14, last)):
            expected[start + 4 * i] = ld(r, 12, 8 * i)
    assert menu == expected and len(menu) == 48
    expected = {0x743C: ld(7, 17, 48, 6)}
    for j in (0, 1):
        p = 0x73C4 + 60 * j
        expected[p] = ld(7, 2, (5188 + 8 * j - STATE) % 4096, 4)
        for i in (0, 1):
            expected[p + 20 + 4 * i] = ld(17 + i, 6 + i, 16 + 32 * j, 6)
        for i in range(3):
            expected[p + 36 + 8 * i] = ld(7, 18, 24 + 8 * i)
    assert opening == expected and len(opening) == 13

    stores = ops(0x6DA8, 0x7164, 35)
    local = {p: w for p, w in stores.items() if w >> 15 & 31 not in (2, 10)}
    expected = {
        0x6E24: sd(31, 7, 16, 2),
        0x6E74: sd(22, 31, 48, 2),
        0x6EDC: sd(22, 31, 52, 2),
        0x6E80: sd(24, 22, 48, 2),
        0x6EE8: sd(24, 22, 48, 2),
        0x6FE0: sd(13, 20, 0),
        0x6FE4: sd(14, 20, 8),
        0x715C: sd(3, 22, 56),
    }
    for i in range(3):
        expected[0x7140 + 4 * i] = sd(13 + i, 30, 8 * i)
        expected[0x7150 + 4 * i] = sd(13 + i, 22, 8 * i)
    assert local == expected and len(stores) == 48
    print(
        "menu loads",
        len(menu),
        "opening loads",
        len(opening),
        "stores through other bases",
        len(local),
    )


class Reader(Image):
    stage = None

    def run(self, pc, end, **opts):
        self.stage = {0x6DA8: "menu", 0x73B4: "opening"}.get(pc)
        result = super().run(pc, end, **opts)
        self.stage = None
        return result

    def get(self, p, n=8):
        if self.stage and p < 0x100000 and p + n > lower.BASE:
            k, offset = divmod(p - self.bank, 64)
            assert 0 <= k < 70 and offset + n <= 64
            if self.stage == "menu":
                # Refuse even a transient or partial read of a mark.
                assert offset + n <= 24 or offset >= 48
                if offset < 24:
                    assert offset in (0, 8, 16) and n == 8
                    label = "quarter" if k < 20 else "half"
                elif offset == 56:
                    assert n == 8
                    label = "quarter flag" if k < 20 else "half flag"
                else:
                    assert k >= 20 and offset in (48, 52) and n == 4
                    label = "quarter link"
            else:
                if offset < 48:
                    assert offset in (24, 32, 40) and n == 8
                    label = "quarter mark" if k < 20 else "half mark"
                else:
                    assert offset in (48, 52) and n == 4
                    label = "nonce" if k < 20 else "open link"
            self.reads[label] += 1
        return super().get(p, n)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    vm = Reader(sys.stdin.read())
    inventory(vm)
    all_reads = Counter()
    for d, c in lower.COUNT.items():
        p, o, _, _ = lower.sample(d)
        vm.bank = lower.BASE + lower.STRIDE * o
        vm.reads = Counter()
        vm.put(4320, p)
        source = [((1 << 128) + 15053 * i + 331 * i * i) for i in range(8 << d)]
        for i, x in enumerate(source):
            vm.put(lower.CACHE + 32 * i, x, 24)
        lower.check_menus(d, vm, source, {})
        l, r, *_ = lower.prefix(c)
        half = l + r
        assert vm.reads == Counter(
            {
                "half flag": 64 * 2 * c,
                "half": 64 * 6 * c,
                "quarter flag": 64 * 2 * half,
                "quarter link": 64 * 2 * half,
                "quarter": 64 * 6 * half,
                "open link": 1024 * 2,
                "nonce": 1024,
                "quarter mark": 1024 * 3,
                "half mark": 1024 * 3,
            }
        )
        all_reads += vm.reads
    print("menu and opening reads", sorted(all_reads.items()))
    print(
        "menu cache loads",
        all_reads.total() - 3072 * 9,
        "opening cache loads",
        3072 * 9,
    )


if __name__ == "__main__":
    main()
