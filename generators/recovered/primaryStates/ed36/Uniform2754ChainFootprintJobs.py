"""Share the framing of CompactJob theorems, keeping each explicit goal and module."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

import Uniform2754ChainFootprintCaps as caps
from Uniform2754ChainStorePackEmit import require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintJobs"
HEADER = f"import {HELPER}\n"
PROOF = re.compile(rf"({caps.PREFIX}([0-9]+)K16)(?:S([01])B([0-9]+)|P([0-9]+))")
SOURCE = re.compile(r"^theorem (\w+) : (.+) := by decide \+kernel$", re.M)
PRODUCT = re.compile(r"product (\d+) 16 caps0 caps([01]) (\d+) (\d+) = (0x[0-9a-f]+)")
SHIFT = re.compile(r"\(s9_shift% (\d+) (\d+)\)")
FRAME = re.compile(r"import (\w+)\ns9_job (\d+) (\w+) : (.+)\n")


def original(base: str, i: str, name: str, goal: str) -> str:
    ns = f"Uniform2754.PackedHistory.Sweep.Job{i}K16"
    return (f"import {base}\nnamespace {ns}\nset_option maxHeartbeats 18000000\n"
            "set_option maxRecDepth 60000\nset_option exponentiation.threshold 4000000\n"
            f"theorem {name} : {goal} := by decide +kernel\n#print axioms {name}\nend {ns}\n")


def restore(text: str) -> str:
    m = FRAME.fullmatch(text)
    require(m, "bad proof framing")

    def expand(t):
        v, k = map(int, t.groups())
        require(0 < v < (1 << 64) and v % 2 and k <= 896, "bad product literal")
        return hex(v << k)

    return original(m[1], m[2], m[3], SHIFT.sub(expand, m[4]))


def convert(module: str, text: str) -> str:
    m = PROOF.fullmatch(module)
    require(m and int(m[2]) < 116 and str(int(m[2])) == m[2], "unexpected job name")
    base, job, side, first, j = m.groups()
    thm = SOURCE.search(text)
    require(thm, "missing kernel check")
    name, goal = thm.groups()
    require(original(base, job, name, goal) == text, "changed job proof template")
    if side is not None:
        require(name == f"part{side}_{first}" and goal == f"piece plan{side} 16 {first} caps{side} = true",
                "unexpected piece statement")
    else:
        p = PRODUCT.fullmatch(goal)
        require(p and name == f"dot{j}" and int(p[3]) == 2048-int(j) and int(p[4]) == int(p[3])+1,
                "unexpected product statement")
        target = int(p[5], 16)
        require(target > 0, "expected a positive target")
        k = (target & -target).bit_length()-1
        goal = goal[:-len(p[5])] + f"(s9_shift% {target >> k} {k})"
    result = f"import {base}\ns9_job {job} {name} : {goal}\n"
    require(restore(result) == text, "cannot recover original proof")
    return result


def overlay(inputs: dict[str, str]) -> dict[str, str]:
    """Read plans after the Caps overlay. The new helper re-exports that decoder."""
    proofs = [n for n in inputs if PROOF.fullmatch(n)]
    plans = {n for n in inputs if caps.BASE.fullmatch(n)}
    require(proofs and len(proofs)+len(plans) == len(inputs), "unrecognized job module")
    require({PROOF.fullmatch(n)[1] for n in proofs} <= plans, "missing parent plan")
    data = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")}
    for name in sorted(plans):
        text = inputs[name]
        require(text.startswith(caps.HEADER) and text.count(caps.HEADER) == 1, "expected packed plan")
        data[name] = HEADER + text[len(caps.HEADER):]
    for name in sorted(proofs):
        data[name] = convert(name, inputs[name])
    return data


def audit(inputs: dict[str, str]) -> str:
    """Require every original theorem name and full type in the rebuilt modules."""
    proofs = sorted(n for n in inputs if PROOF.fullmatch(n))
    require(proofs, "no endpoint checks")
    lines = [f"import {n}" for n in proofs]
    for module in proofs:
        convert(module, inputs[module])
        job = PROOF.fullmatch(module)[2]
        name, goal = SOURCE.search(inputs[module]).groups()
        ns = f"Uniform2754.PackedHistory.Sweep.Job{job}K16"
        lines.extend([f"namespace {ns}", f"example : {goal} := {name}", f"end {ns}"])
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=Path, default=ROOT, help="current CompactJob source directory")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="also check every original statement and name")
    parser.add_argument("--check", action="store_true", help="also replay the jobs using Lean")
    args = parser.parse_args()
    dest = args.out.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        parser.error("expected a new or empty directory")
    raw = {p.stem: p.read_text(encoding="utf8") for p in args.jobs.glob(caps.PREFIX + "*.lean")}
    packed = caps.overlay({n: s for n, s in raw.items() if caps.BASE.fullmatch(n)})
    cap = packed.pop(caps.HELPER)
    data = {caps.HELPER: cap, **overlay({**raw, **packed})}
    if args.audit:
        data[HELPER + "Audit"] = audit(raw)
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in data.items():
        with (dest / (name + ".lean")).open("xb") as f:
            f.write(text.encode("utf8"))
    actual = {p.stem: p.read_bytes().decode("utf8") for p in dest.glob("*.lean")}
    require(actual == data, "unexpected files or bytes")
    for name, source in raw.items():
        if name in packed:
            restored = caps.reconstruct(actual[name].replace(HEADER, caps.HEADER, 1))
        else:
            restored = restore(actual[name])
        require(restored == source, f"reconstruction mismatch for {name}")
    extra = len(data.get(HELPER + "Audit", "").encode("utf8"))
    print("Inputs", len(raw), "source bytes", sum(len(s.encode()) for s in raw.values()),
          "production including both helpers", sum(len(s.encode()) for s in data.values()) - extra)
    if args.audit:
        print("Additional audit bytes", extra)
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
