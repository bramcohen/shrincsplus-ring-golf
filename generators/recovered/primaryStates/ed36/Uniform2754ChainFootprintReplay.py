"""Group the paired-low checks for the competition build, retaining separate proofs."""
from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

import Uniform2754ChainFootprintRuns as runs
from Uniform2754ChainStorePackEmit import require

HEADER = re.compile(r"(?:import [\w.]+\n)+")
SERIAL = "set_option Elab.async false\n"
P = runs.PREFIX
BAND = re.compile(P + r"(\d+)B(\d+)(W|X\d+)?$")


def split(source: str) -> tuple[list[str], str]:
    h = HEADER.match(source)
    require(h is not None, "expected plain imports")
    body = source[h.end():]
    require(not re.search(r"(?m)^import ", body), "displaced import")
    return [l[7:] for l in h[0].splitlines()], body


def digest(data: dict[str, str]) -> str:
    h = sha256()
    for name, txt in sorted(data.items()):
        h.update((name + "\0" + txt + "\0").encode())
    return h.hexdigest()


def grouped(files: dict[str, str], span: int) -> dict[str, str]:
    """Keep B2 as the last import for Open. Keep Open and Done in separate files."""
    require(1 <= span <= 9, "expected 1 to 9 stages per group")
    chunks = {}
    redirect = {}
    for q in runs.LOADS:
        stages = list(runs.BANDS)
        for i in range(0, len(stages), span):
            bands = stages[i:i+span]
            label = f"{P}{q}B{bands[-1]}"
            names = []
            for b in bands:
                head = f"{P}{q}B{b}"
                names.append(head)
                if q == 17:
                    names.append(head + "W")
                x = 0
                while x < 9:
                    key = head + "X" + str(x)
                    imports, body = split(files[key])
                    require(imports == [head], f"unexpected imports in {key}")
                    m = re.fullmatch(rf"s9_part {q} {b} {x} (\d+)\n", body)
                    require(m is not None and int(m[1]) > 0, f"unexpected interval in {key}")
                    names.append(key)
                    x += int(m[1])
                require(x == 9, f"bad coverage in {head}")
            chunks[label] = names
            for name in names:
                require(name not in redirect, f"duplicate {name}")
                redirect[name] = label
    require(set(redirect) == {n for n in files if BAND.fullmatch(n)}, "stage set changed")
    require(len(redirect) == 861, "expected 198 stages, 654 parts and nine wide checks")

    # Never change proof bodies. Drop internal imports only when the earlier
    # declaration has already been emitted. Redirect every other consumer.
    out = {}
    consumed = Counter()
    for label in files:
        if label in redirect and label not in chunks:
            continue
        members = chunks.get(label, [label])
        external, bodies, seen = {}, [], set()
        for name in members:
            imports, body = split(files[name])
            for dep in imports:
                dest = redirect.get(dep, dep)
                if dest == label:
                    require(dep in seen, f"unavailable internal dependency {name} -> {dep}")
                else:
                    external[dest] = None
            bodies.append(body)
            consumed[name] += 1
            seen.add(name)
        header = "".join(f"import {d}\n" for d in external)
        pre = SERIAL if label in chunks else ""
        out[label] = header + pre + "".join(bodies)
        deps, payload = split(out[label])
        require(deps == list(external), f"import mismatch in {label}")
        require(payload.removeprefix(pre) == "".join(split(files[n])[1] for n in members),
                f"changed body in {label}")
        require(all(not d.startswith(P) or d in chunks or d in files and d not in redirect
                    for d in deps), f"missing dependency of {label}")
    require(consumed == Counter(files.keys()), "not a partition")
    ordered = runs.ordered(out)
    closure = {f"{P}{q}Done" for q in runs.LOADS}
    for name in reversed(ordered):
        if name in closure:
            closure.update(d for d in split(ordered[name])[0] if d in ordered)
    require(closure == set(ordered), "unreachable source")
    return ordered


def shared_low(data: dict[str, str]) -> dict[str, str]:
    """Change only the proof tactic used by the 654 generated part theorems."""
    name = "Uniform2754ChainFootprintLow"
    helper = data[runs.HELPER]
    stem = 's!"theorem part{x} : test raw offers {x} {n} = true := by'
    original = stem + ' decide +kernel"'
    fast = (stem + r'\n  unfold raw {if q == 17 then "stage" else "trimStage"}'
            + r'\n  rw [← Replay.sharedLow_eq]\n  decide +kernel"')
    require(helper.count(original) == 1, "unexpected part command")
    out = dict(data)
    out[name] = (runs.ROOT / (name + ".lean")).read_text(encoding="utf8")
    out[runs.HELPER] = helper.replace(original, fast)
    require(out[runs.HELPER].replace(fast, original) == helper, "changed command")
    parts = 0
    for mod, body in data.items():
        n = len(re.findall(r"(?m)^s9_part ", body))
        if n:
            out[mod] = f"import {name}\n" + body
            parts += n
    require(parts == 654, "expected 654 part proofs")
    return runs.ordered(out)


def shared_opening(data: dict[str, str]) -> dict[str, str]:
    """Rewrite each of the three inequalities per load to the proved launch form."""
    name = "Uniform2754ChainFootprintOpening"
    out = dict(data)
    out[name] = (runs.ROOT / (name + ".lean")).read_text(encoding="utf8")
    original = " := by decide +kernel"
    fast = " := by\n  rewrite [← Replay.launch_eq]\n  decide +kernel"
    seen = set()
    for mod, body in data.items():
        match = re.fullmatch(P + r"(\d+)B2(?:Open|At(?:16|32|64))", mod)
        if not match or "theorem " not in body:
            continue
        q = int(match[1])
        d = 8 if q < 26 else 9
        pattern = (rf"(?m)^theorem at(16|32|64) : opening \1 {q} {d} result ≤ "
                   + r"\d+ \* \1\^" + str(q) + re.escape(original) + "$")
        widths = re.findall(pattern, body)
        require(len(widths) == body.count(original) and widths, f"changed proof in {mod}")
        for width in widths:
            require((q, width) not in seen, f"duplicate opening {q}, {width}")
            seen.add((q, width))
        headers, payload = split(body)
        changed = payload.replace(original, fast)
        require(changed.replace(fast, original) == payload, f"changed interface in {mod}")
        out[mod] = "".join(f"import {m}\n" for m in [name, *headers]) + SERIAL + changed
    require(seen == {(q, w) for q in runs.LOADS for w in ("16", "32", "64")},
            "missing opening inputs")
    return runs.ordered(out)


def main() -> None:
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path)
    cli.add_argument("--span", type=int, choices=range(1, 10), default=9)
    cli.add_argument("--share-low", action="store_true",
                     help="share gain vectors by total inside each kernel check")
    cli.add_argument("--share-opening", action="store_true",
                     help="share rows of each opening with the same total and flag")
    args = cli.parse_args()
    original = runs.ordered(runs.overlay(), complete=True)
    files = grouped(original, args.span)
    if args.share_low:
        files = shared_low(files)
    if args.share_opening:
        files = shared_opening(files)
    if args.out is not None:
        dest = args.out.resolve()
        dest.mkdir(parents=True, exist_ok=True)
        require(not any(dest.iterdir()), "output directory must be empty")
        for name, body in files.items():
            with (dest / (name + ".lean")).open("xb") as f:
                f.write(body.encode())
        require({p.stem: p.read_bytes().decode() for p in dest.iterdir()} == files,
                "emitted bytes differ")
    for label, data in (("original", original), ("grouped", files)):
        print(label, "files", len(data), "bytes", sum(len(s.encode()) for s in data.values()),
              "max", max(len(s.encode()) for s in data.values()), "sha256", digest(data))


if __name__ == "__main__":
    main()
