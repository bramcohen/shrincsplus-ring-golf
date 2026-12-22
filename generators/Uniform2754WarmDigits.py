"""Generate the signed replay certificates checked by Lean.

The 16 selection masks determine the word profiles. Each profile specializes
to a straight-line expression for the relevant exponent pair. Group adjacent
patterns to keep each exact residue check within the kernel memory budget.
"""

import argparse
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from Uniform2754WarmReplay import atoms, counts, jobs, rows, ws, write_input, emit

PREFIX = "Uniform2754WarmReplay"
ns = "Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract"


@cache
def basis(mask):
    result = Counter()
    for word, weight in ws.items():

        def lose(i, j):
            m = mask & ((1 << j) - (1 << i))
            return counts(m)[tuple(x if m >> k & 1 else 8 for k, x in enumerate(word))]

        def exits(i):
            return sum(
                lose(i, j) << (3 - j) for j in range(i, 4) if not (mask >> j & 1)
            )

        a, b = exits(0), lose(0, 4)
        h = tuple(8 * lose(i, i + 1) + 16200 * (not (mask >> i & 1)) for i in range(4))
        v = tuple(16200 + (exits(i + 1) << i) for i in range(4))
        y = tuple(lose(i + 1, 4) << i for i in range(4))
        result[a, b, h, v, y] += weight
    return result


def mask_of(p):
    return sum(int(x[0]) << i for i, x in enumerate(p))


def code(p):
    return sum((4 * s + 2 * x + y) * 8 ** (3 - i) for i, (s, x, y) in enumerate(p))


hdr = f"""{ns}
open Pool _root_.Uniform2754.WarmReplayDigit
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 4000000
"""


def pack(z):
    assert max(z) < 2**20 and min(z) >= 0
    return sum(x << (20 * j) for j, x in enumerate(z))


def profile(i):
    z = []
    for (a, b, h, v, y), wt in basis(i).items():
        z.append((a, b, *(c for t in zip(h, v, y) for c in t), wt))
    z.sort()
    k = sum(pack(a) << (300 * j) for j, a in enumerate(z))
    n = sum(4 * (8 ** (3 - j)) for j in range(4) if i >> j & 1)
    return f"""def table{i} : Profiles := warmProfiles% {len(z)} {hex(k)}
theorem table{i}_ok : tidyProfiles (profiles (frontPattern {n})) = table{i} := by apply eq_of_beq; decide +kernel
"""


def scoredef(p, w):
    i = mask_of(p)
    n = code(p)
    z = []
    for (a, b, h, v, y), wt in basis(i).items():
        k = (a, b, *(c for t in zip(h, v, y) for c in t), wt)
        x = sum(h[j] * p[j][1] + v[j] * p[j][2] for j in range(4))
        y = sum(y[j] * p[j][2] for j in range(4))
        z.append((k, (a, b, x, y, wt)))
    projected = Counter()
    for _, a in z:
        projected[a[:4]] += a[4]
    assert projected == atoms(p)
    k = sum(pack(a) << (100 * j) for j, (_, a) in enumerate(sorted(z)))
    return f"""noncomputable def r{w}_{n} : ℕ → ℕ → ℕ := warmScore% {w} {len(z)} {hex(k)}
theorem r{w}_{n}_eq (c : ℕ) : expanded {w} r{w}_{n} c = rankPack (2^{w}) c (ranks (frontPattern {n}) c) :=
  expanded_eq (p := frontPattern {n}) (w := {w}) (r := r{w}_{n}) (L := table{i}) table{i}_ok (fun _ _ => rfl) c
"""


def batches(height):
    patterns = sorted({p for (h, u), l in jobs() if h == height for p in l})
    batch = []
    count = 0
    for p in patterns:
        n = len(basis(mask_of(p)))
        if count + n > 5700 or len(batch) >= 48:
            yield batch
            batch = []
            count = 0
        batch.append(p)
        count += n
    if batch:
        yield batch


def batchsrc(h, j, part):
    top = h == 9
    w, A, T, cache = (
        (2048, 179, "WarmGrid.midpoint", "Top.") if top else (1280, 56, "baseGuard", "")
    )
    imports = (
        "".join(f"import {PREFIX}Profiles{i}\n" for i in range(4))
        + "import Uniform2754WarmReplayBatch\n"
        + (
            "import Uniform2754WarmReplayTop\n"
            if top
            else "import Uniform2754WarmReplayCache\n"
        )
    )
    cuts = []
    for (height, u), l in jobs():
        if height != h:
            continue
        pats = [p for p in part if p in l]
        if pats:
            tag = str(h) + str(u[0]) + str(u[1])
            imports += f"import Uniform2754RimArithmeticScaleAdaptiveSupport{tag}\n"
            cuts.append((tag, pats))
    s = imports + "namespace " + hdr + f"namespace B{h}_{j}\n"
    for p in part:
        s += scoredef(p, w)
    for tag, pats in cuts:
        s += f"namespace C{tag}\nopen Adaptive.Support{tag}\n"
        for p in pats:
            n = code(p)
            s += f"""def m{n} : ℤ := replayWord% ({cache}cachedMessage right{n})
theorem m{n}_ok : m{n} = message (2^{w}) {A} {T} right{n} :=
  Eq.trans (by decide +kernel : m{n} = {cache}cachedMessage right{n})
    (({cache}cachedMessage_eq _).trans (fastMessage_eq _ _ _ _))
"""
        s += (
            "def segment : Routes := [\n  "
            + ",\n  ".join(f"(frontPattern {code(p)},right{code(p)})" for p in pats)
            + "]\n"
        )
        s += (
            "noncomputable def acc (c : ℕ) : ℤ :=\n  "
            + " + (\n  ".join(
                f"expanded {w} r{w}_{code(p)} c * m{code(p)}" for p in pats
            )
            + " + 0"
            + ")" * (len(pats) - 1)
            + "\n"
        )
        s += (
            f"theorem valid : SumEq {w} {A} {T} segment acc :=\n  "
            + "".join(f"SumEq.cons r{w}_{code(p)}_eq m{code(p)}_ok (\n  " for p in pats)
            + "SumEq.nil"
            + ")" * len(pats)
            + "\n"
        )
        s += f"end C{tag}\n"
    return s + f"end B{h}_{j}\nend {ns}\n"


def hexword(s):
    s = s.zfill((len(s) + 511) // 512 * 512)
    return (
        "warmHex%[\n"
        + ",\n".join("0x" + s[i : i + 512] for i in range(0, len(s), 512))
        + "]"
    )


def certsrc(h, j, d):
    top = h == 9
    w, A, T, n = (
        (2048, 179, "WarmGrid.midpoint", 6) if top else (1280, 56, "baseGuard", 29)
    )
    s = (
        f"import {PREFIX}Batch{h}_{j}\nimport Uniform2754WarmReplayLiteral\nnamespace "
        + hdr
        + f"namespace B{h}_{j}\n"
    )
    sums = sorted(d.glob(f"{A}-{j}-*"))
    assert sums
    tags = []
    for f in sums:
        tag = str(h) + f.name.split("-")[-1].zfill(2)
        tags.append(tag)
        a = f.read_text().splitlines()
        assert len(a) == n
        s += f"namespace C{tag}\n"
        for c, z in enumerate(a):
            s += f"def v{c} : ℤ := {hexword(z)}\n"
        s += (
            "def residue : ℕ → ℤ\n"
            + "".join(f"  | {c} => v{c}\n" for c in range(n))
            + "  | _ => 0\n"
        )
        s += f"end C{tag}\n"

    for c in range(n):
        s += (
            f"theorem row{c} :\n    "
            + " ∧\n    ".join(
                f"C{tag}.acc {c} % modulus {w} {c} = C{tag}.v{c}" for tag in tags
            )
            + " := by decide +kernel\n"
        )
    for i, tag in enumerate(tags):
        proj = ".2" * i + (".1" if i < len(tags) - 1 else "")
        s += f"""theorem eq{tag} : Residues {w} {A} {T} C{tag}.segment {n} C{tag}.residue := by
  apply C{tag}.valid.checked
  intro c hc
"""
        for c in range(n):
            s += f"  by_cases e : c = {c}\n  · subst c; exact row{c}{proj}\n"
        s += "  omega\n"
    return s + f"end B{h}_{j}\nend {ns}\n"


def join(h, cut):
    top = h == 9
    w, A, T, n = (
        (2048, 179, "WarmGrid.midpoint", 6) if top else (1280, 56, "baseGuard", 29)
    )
    u = cut[0] * 10 + cut[1]
    tag = f"{h}{u:02d}"
    js = [j for j, b in enumerate(batches(h)) if any(p in rows(h, cut) for p in b)]
    s = "".join(f"import {PREFIX}Cert{h}_{j}\n" for j in js)
    if top:
        s += "import Uniform2754RimArithmeticScaleAdaptiveEarly\n"
    s += "namespace " + hdr + f"namespace S{tag}\n"
    lhs = "Adaptive.earlyRoutes" if top else f"Adaptive.Support{tag}.routes"
    s += (
        "def combined (c : ℕ) :=\n  "
        + " +\n  ".join(f"B{h}_{j}.C{tag}.residue c" for j in js)
        + "\n"
    )
    s += (
        f"theorem joined : Residues {w} {A} {T} {lhs} {n} combined :=\n  B{h}_{js[0]}.eq{tag}"
        + "".join(f"\n    |>.append B{h}_{j}.eq{tag}" for j in js[1:])
        + "\n"
    )
    target = "WarmGrid.target" if top else f"WarmGrid.midpoint {cut}"
    s += f"""
def test (c h : ℕ) :=
  compareDigit (2^{w}) (28+29*h) (combined c % modulus {w} c)
    (total h * {target} c h) (2^{w-1})

theorem allDigits : ∀ c h, c < {n} → c+h ≤ 28 →
    compareDigit (2^{w}) (28+29*h)
      (packedSum (2^{w}) {A} {T} {lhs} c % (2^{w})^(29*(29-c)))
      (total h * {target} c h) (2^{w-1}) = true := by
  have e : (List.range {n}).all (fun c => (List.range (29-c)).all (test c)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range] at e
  intro c h hc hh
  have t := joined c hc
  unfold modulus at t
  rw [t]
  exact e c hc h (by omega)

#print axioms allDigits
end S{tag}
end {ns}
"""
    return s


def generate(output, sums):
    output.mkdir(parents=True, exist_ok=True)

    def put(name, s):
        path = output / (PREFIX + name + ".lean")
        path.write_text(
            "-- Generated by generators/Uniform2754WarmDigits.py from the signed replay formulas.\n"
            + s
        )
        print(sha256(path.read_bytes()).hexdigest(), path.name, sep="  ")

    for j in range(4):
        s = (
            "import Uniform2754WarmReplayLiteral\nimport Uniform2754WarmReplayBasis\nnamespace "
            + hdr
        )
        s += "".join(profile(i) for i in range(4 * j, 4 * j + 4))
        put(f"Profiles{j}", s + f"end {ns}\n")
    for h in (9, 5):
        for j, b in enumerate(batches(h)):
            put(f"Batch{h}_{j}", batchsrc(h, j, b))
            put(f"Cert{h}_{j}", certsrc(h, j, sums))
    for (h, u), _ in jobs():
        put(f"Join{h}{u[0]}{u[1]}", join(h, u))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--gmp", type=Path, help="optional GMP installation prefix")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        sums = path / "sums"
        sums.mkdir()
        exe = path / "replay"
        cpp = Path(__file__).with_name("Uniform2754WarmReplay.cpp")
        flags = (
            [] if args.gmp is None else [f"-I{args.gmp}/include", f"-L{args.gmp}/lib"]
        )
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                *flags,
                str(cpp),
                "-lgmpxx",
                "-lgmp",
                "-o",
                str(exe),
            ],
            check=True,
        )
        bounds = {h: {b[-1] for b in batches(h)} for h in (5, 9)}
        data = path / "input"
        with data.open("w") as f, redirect_stdout(f):
            write_input(bounds)
        with data.open() as f:
            result = subprocess.run(
                [str(exe), str(sums)],
                stdin=f,
                stdout=subprocess.PIPE,
                check=True,
                text=True,
            )
        args.out.mkdir(parents=True, exist_ok=True)
        emit(result.stdout, args.out)
        generate(args.out, sums)


if __name__ == "__main__":
    main()
