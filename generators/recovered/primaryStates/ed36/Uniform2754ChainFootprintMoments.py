"""Project the six CompactRows data modules from their original keys and offsets."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

import Uniform2754ChainFootprintLayout as layout
from Uniform2754ChainFootprintLayout import BASE, PAGE, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintMoments"
IMPORT = f"import {HELPER}\n"
ALPHABET = "Alias29Alphabet"
PINS = (
    "c7967f2edbe92a9a700912a0eac10159838ce98a938d7bb0062bce504f1e8b6e",
    "864bd59fd3af67e06dd31e8b33acf3d3817edee95c7043ddbc512a6cb28974dc",
    "106dd8e94c3f86c5316b6d3e591fd24bb059ec74be6ec41e119f00e948e2f7d3",
    "96fc3f5de217cbc69bae781ef0730e9ee61a87d0615776249d6b8eb5eff977ba",
    "224d0ab5d57edc441e86c8a94b83cc9458537d7efe1ac22a6ccc943330e5cf50",
    "30402fc4141c9658db93de6b5f7e98cb9d43fc96489841fc991afdc00929d15f",
    "f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210",
)


def alphabet() -> str:
    text = (layout.ROOT / (ALPHABET + ".lean")).read_text(encoding="utf8")
    require(sha256(text.encode()).hexdigest() == PINS[6], "alphabet changed")
    return text


def source(i: int) -> str:
    require(0 <= i < 6, "expected a shape from zero through five")
    text = layout.source(i)
    require(sha256(text.encode()).hexdigest() == PINS[i], "row source changed")
    return text


def generate(i: int, audit: bool = False) -> tuple[str, str]:
    """Preserve the original match arms and pass their descriptors to the macro."""
    old = source(i)
    seen = set()
    arms = []
    checks = []

    def replace(m):
        k, r, h, n = map(int, m.groups()[:4])
        key = k, r, h
        require(n == k+h <= 8 and 0 <= h <= 4 and key not in seen, "bad index")
        require(r in ((0,) if i < 4 else (0, 1, 2, 5, 6)), "bad role")
        d, x = m[5], m[6]
        j = len(seen)
        seen.add(key)
        packet = f"(s9_end_row% {k} {r} {h} {d})"
        arms.append(f"  | {j} => {packet}")
        checks.append(f"theorem row{j} : witness {j} = ({d}, {x}) := rfl\n#print axioms row{j}")
        return m[0].split("⟨")[0] + packet

    body = PAGE.sub(replace, old)
    require(len(seen) == old.count("End.expand ") == (8, 30, 30, 30, 130, 130)[i],
            "incomplete table")
    wrap = f"s9_make_rows% {i}\n"
    if not audit:
        require(body.count("def blob ") == 1, "missing definition")
        return BASE + str(i), IMPORT + body.replace("def blob ", wrap + "def blob ")
    ns = f"Uniform2754.ChainFootprint.Moments.Audit{i}"
    lines = [
        IMPORT, f"namespace {ns}",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 12000",
        "set_option exponentiation.threshold 200000",
        wrap + "def witness : Nat → Nat × Nat",
        *arms, "  | _ => (0, 0)", *checks, f"end {ns}", "",
    ]
    return HELPER + "Audit" + str(i), "\n".join(lines)


def overlay(audit: bool = False, shapes=range(6)) -> dict[str, str]:
    letters = alphabet()
    data = {ALPHABET: letters} if audit else {}
    data[HELPER] = (ROOT / f"{HELPER}.lean").read_text(encoding="utf8")
    data.update(generate(i, audit) for i in shapes)
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="compare the emitted terms with the original data")
    parser.add_argument("--index", type=int, choices=range(6), help="emit only this shape")
    parser.add_argument("--check", action="store_true", help="also run Lean in the project environment")
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        parser.error("expected a new or empty directory")
    shapes = range(6) if args.index is None else [args.index]
    sources = overlay(args.audit, shapes)
    out.mkdir(parents=True, exist_ok=True)
    for name, text in sources.items():
        with (out / (name + ".lean")).open("xb") as f:
            f.write(text.encode("utf8"))
    actual = {p.stem: p.read_bytes().decode("utf8") for p in out.glob("*.lean")}
    require(actual == sources, "emitted bytes differ")
    print("Emitted", len(sources), "files,", sum(len(t.encode()) for t in sources.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(out, sources)


if __name__ == "__main__":
    main()
