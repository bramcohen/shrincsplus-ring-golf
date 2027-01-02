"""Rebuild the RT-14 tree without replacing the working tree or index."""
from collections import Counter
import os
import re
import sys
from pathlib import Path
import subprocess
import tempfile

BASE = "561069c34debdb36deebb6ee699de37850895de3"
PINS = """
16a498a2bfea3af5f2c861da02e8f8701ade4ba0
ad49831ea5302a6ce03f3be0427e7e190ace20e4
3322c5540a2e4abf963b705adbd69970528c9346
70cc044bd3bc126a03de2187b87b67ad96b58f8c
ef9054dce4bbd734b8ea394350c9e8a1385b36af
621364ce0b063aa8ebf775018d2a203af1e1f49b
d4d6bb850db3010a2e014643c134d6008bddc707
116bc0ac0b94a1faa9d805c0a6f47b11df8aec06
4b2f747356563e5a67093cef53291216db0822f5
fa76a6e26b7d657aceedc67aeb2d9429e30c44dc
""".split()
BIN = "src/Uniform2752InteriorBandSieveBinsData5"
EXPECTED = "d51bc9e062e5247b0eddd42c40a648f7b418961f"


def escape_literals(source, target):
    """Screen the emitted ASCII data strings for the pinned raw comment scanner."""
    literal = re.compile(r'"(?:[^"\\\n]|\\.)*"')
    counts = Counter()

    def clean(match):
        s = match[0]
        if not any(marker in s for marker in ("/-", "-/", "--")):
            return s
        if "\\" in s or not s.isascii():
            raise ValueError("Expected unescaped ASCII data")
        out = re.sub(r"/(?=-)|(?<=-)/|-(?=-)", lambda m: "\\x%02x" % ord(m[0]), s)
        assert out.replace("\\x2f", "/").replace("\\x2d", "-") == s
        assert not any(marker in out for marker in ("/-", "-/", "--"))
        counts["strings"] += 1
        counts["added"] += len(out) - len(s)
        return out

    if not (source / "claim.json").is_file() or source.resolve() in target.resolve().parents:
        raise ValueError("Use a venue tree and a separate absent destination")
    target.mkdir()
    for path in sorted(source.rglob("*")):
        dest = target / path.relative_to(source)
        if path.is_dir():
            dest.mkdir()
            continue
        a = path.read_bytes()
        b = literal.sub(clean, a.decode()).encode() if path.suffix == ".lean" else a
        if b != a:
            counts["files"] += 1
        dest.write_bytes(b)
    print(counts)


def run(index):
    env = dict(os.environ, GIT_INDEX_FILE=str(index))

    def git(*args, data=None):
        return subprocess.check_output(["git", *args], input=data, env=env)

    git("read-tree", BASE)
    original = {}
    for row in git("ls-tree", "-r", BASE, "src").decode().splitlines():
        meta, path = row.split("\t")
        original[path] = meta.split()[2]
    seen = set()
    for pin in PINS:
        edits = git("diff-tree", "--no-commit-id", "-r", "--no-renames",
                    "--no-abbrev", pin + "^", pin, "--", "src").decode().splitlines()
        entries = []
        for edit in edits:
            header, path = edit.split("\t")
            oldmode, mode, old, new, kind = header.split()
            assert mode == "100644"
            assert (oldmode, kind) in {(":100644", "M"), (":000000", "A")}
            if path == BIN + "Rows.lean":
                # The older source keeps the proof below the rows definition.
                path = BIN + ".lean"
                source = git("show", BASE + ":" + path)
                before, after = (git("cat-file", "blob", blob).split(
                    b"\nend Uniform2752InteriorBandSieveBinsData5\n")[0]
                    for blob in (old, new))
                assert source.startswith(before)
                new = git("hash-object", "-w", "--stdin",
                          data=after + source[len(before):]).decode().strip()
            else:
                assert original.get(path, "0" * 40) == old
            assert path not in seen
            seen.add(path)
            entries.append(f"{mode} {new}\t{path}\n")
        git("update-index", "--index-info", data="".join(entries).encode())
        print(pin[:10], len(entries))
    tree = git("write-tree").decode().strip()
    assert tree == EXPECTED
    print("files", len(seen), "tree", tree)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) == 4 and sys.argv[1] == "--escape":
        escape_literals(Path(sys.argv[2]), Path(sys.argv[3]))
        sys.exit(0)
    with tempfile.TemporaryDirectory() as scratch:
        run(Path(scratch).resolve() / "index")
