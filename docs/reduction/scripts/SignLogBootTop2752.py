"""Compare the startup code windows and check the interpreter step budgets."""
import re
import subprocess
import sys
from pathlib import Path


def code(text):
    words = []
    for count, block in re.findall(r"blocks 32 (\d+) \[([^\]]+)\]", text):
        for s in re.findall(r"0x[0-9a-fA-F]+", block):
            words.extend((int(s, 16) >> (32 * j)) & 0xffffffff
                         for j in range(int(count)))
    return words


def check(src, before_cap):
    old = code((src / "SignImage2752.lean").read_text())
    new = code(before_cap)
    installed = code((src / "SignLogCode2752.lean").read_text())
    assert len(installed) == len(new)
    changes = []
    assert (len(old), len(new)) == (7964, 8006)
    intervals = [(0x1000, 0x1238), (0x1368, 0x136c),
                 (0x1460, 0x151c), (0x151c, 0x1564)]
    for start, end in intervals:
        i, j = (start - 4096) // 4, (end - 4096) // 4
        assert old[i:j] == new[i:j]
        changes.extend((4096 + 4*k, old[k], installed[k])
                       for k in range(i, j) if old[k] != installed[k])
    assert changes == [(0x11d8, 0x02000d37, 0x1fd021ef)]
    assert new[(0x11a0 - 4096) // 4] == 0x73
    copies = 4 + 410 * 21 + 412 * 14
    before_narrow = copies + 1324 + 16517 + 19637
    after_counts = 7 + 398 * 9 + (19 + 1 + 10) + (21 + 7)
    outside = 4 + 1 + before_narrow + after_counts
    assert (copies, before_narrow, after_counts, outside) == (14382, 51860, 3647, 55512)
    assert 2**30 - outside == 1073686312
    print(sum((end - start) // 4 for start, end in intervals),
          "unchanged instruction words,", outside, "steps outside HT3")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[3]
    revision = "65b842e45d25b5eabb3d9e939bbb1143a5835860:src/SignLogCode2752.lean"
    before_cap = (Path(sys.argv[1]).read_text() if len(sys.argv) == 2 else
                  subprocess.check_output(["git", "show", revision], cwd=root, text=True))
    check(root / "src", before_cap)
