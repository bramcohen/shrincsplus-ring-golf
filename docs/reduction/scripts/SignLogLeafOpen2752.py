"""Check the lower prologue closure and the three loaded offer counts."""
from pathlib import Path
import runpy


def check(src):
    here = Path(__file__).resolve().parent
    read = runpy.run_path(str(here / "SignLogBootTop2752.py"))["code"]
    direct = runpy.run_path(str(here / "SignLogReveal2752.py"))["direct"]
    old, new = (read((src / name).read_text())
                for name in ("SignImage2752.lean", "SignLogImage2752.lean"))
    starts = [0x3748, 0x41ec, 0x4d18]
    todo = list(starts)
    seen = set()
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        assert 0x3000 <= p < 0x6000 and p % 4 == 0
        i = (p - 4096)//4
        assert old[i] == new[i]
        todo.extend(direct(p, new[i]))
    assert len(seen) == 113
    limits = []
    for p in starts:
        j = (p + 16 - 4096)//4
        code = new[j:j+10]
        assert len(code) == 10
        assert all((w & 127) in [3, 0x13, 0x23, 0x37] for w in code)
        assert code[1] & 0xfff == 0x437 and code[2] & 0xfffff == 0x40413
        limits.append((code[1] & ~4095) + ((code[2] >> 20)+2048) % 4096 - 2048)
    assert limits == [1100000, 1090041, 1328199]
    print(len(seen), "unchanged prologue and leaf words, offer limits", limits)


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[3] / "src")
