"""Check CH15 staging, import ordering and rejection of stale inputs."""
from __future__ import annotations

import json
from pathlib import Path
from tempfile import TemporaryDirectory

import Uniform2754ChainFootprint as ledger
from Uniform2754ChainFootprintStage import relative, stage


def rejects(fn, *args) -> None:
    try:
        fn(*args)
    except (ValueError, OSError):
        return
    raise AssertionError(f"accepted invalid input to {fn.__name__}")


def main() -> None:
    for name in ("", "..", "X..Y", "/tmp/Z", "X:Y", "X\\Y", "Test.CON", "Z.lpt1", "3", "Y.."):
        rejects(relative, name)
    g = ledger.Graph()
    g.add("A", "import Mathlib.Tactic\ndef a := 1\n")
    g.add("B", "import A\ndef b := a+1\n")
    g.add("Shelf.C", "import A\ndef c := a+2\n")
    g.add("D", "import B\nimport Shelf.C\ndef d := b+c\n")
    g.add("Other", "def other := 2\n")
    with TemporaryDirectory() as t:
        folder = Path(t)
        out = folder / "ready"
        roots = ["D", "B"]
        report = stage(g, roots, out)
        assert report["sha256"] == ledger.describe(g.closure(roots))["sha256"]
        assert report["modules"] == 4
        assert (out / "src/Shelf/C.lean").read_bytes() == g.body("Shelf.C")
        manifest = out / "manifest.jsonl"
        raw = manifest.read_bytes()
        entries = list(map(json.loads, raw.splitlines()))
        assert [r["module"] for r in entries] == ["A", "B", "Shelf.C", "D"]
        assert entries[0]["imports"] == []
        assert entries[-1]["imports"] == ["B", "Shelf.C"]
        assert stage(g, ["B", "D"], out, True) == report
        rejects(stage, g, roots, out)
        rejects(stage, g, [], folder / "empty")
        rejects(stage, g, ["B"], out, True)
        rejects(stage, g, ["Other"], out, True)
        rejects(stage, g, roots, folder / "absent", True)
        manifest.write_bytes(raw[:-1])
        rejects(stage, g, roots, out, True)
        manifest.write_bytes(raw)
        target = out / "src/A.lean"
        target.write_bytes(g.body("A").replace(b"\n", b"\r\n"))
        rejects(stage, g, roots, out, True)
        target.write_bytes(g.body("A"))
        assert stage(g, roots, out, True) == report
        (out / "stray").write_text("extra", encoding="utf8")
        rejects(stage, g, roots, out, True)
        other = folder / "missing"
        stage(g, ["A"], other)
        (other / "src/A.lean").unlink()
        rejects(stage, g, ["A"], other, True)
        g.add("a", "def otherA := 0\n")
        rejects(stage, g, ["A", "a"], folder / "clash")
        g.add("Cycle", "import Cycle\n")
        rejects(stage, g, ["Cycle"], folder / "loop")
    print("Verified source identity, manifest, dependency order and invalid inputs")


if __name__ == "__main__":
    main()
