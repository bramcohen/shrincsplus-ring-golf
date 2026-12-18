"""Produce isolated overlays and Lean comparisons for the S9 source audit."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

import Uniform2754ChainColumnsEmit as columns
import uniform2754_profile_replay as replay
import uniform2754_restore_profiles as regen

ROOT = columns.ROOT
LOW = "Uniform2754PairedLow"
PILOT = "Uniform2754ChainFootprint"
NS = "Alias29.PairLite.Tape.P1"
EXTRA = tuple(range(22, 28))
PROFILE = LOW + "Profile"


def original(name: str) -> str:
    return (ROOT / (LOW + name + ".lean")).read_text(encoding="utf8")


def vector() -> str:
    """Keep the six-lane definitions verbatim, without two retired price tables."""
    s = original("Vector")
    if not s.startswith(f"import {LOW}Upper\n"):
        raise ValueError("unexpected Vector imports")
    cut = s.index("def lite ")
    body = s[:cut].replace(LOW + "Upper", LOW + "Batch") + s[s.index("end " + NS):]
    if re.findall(r"(?m)^def (\w+)", body) != ["row6", "six", "sum6"]:
        raise ValueError("unexpected Vector declarations")
    return body


def rewrite_profile(s: str) -> str:
    """Expose generated tables under the old API so all pricing proofs stay unchanged."""
    s = s.replace("Uniform2754SmallProfileGen", PROFILE)
    return re.sub(r"(?<!Profile)Gen(17|28)B", r"Profile\1B", s)


def profiles() -> dict[str, str]:
    for key in replay.keys():
        if rewrite_profile(replay.proof(key)) != original("Profile" + key):
            raise ValueError(f"profile proof changed: {key}")
    data = {}
    for q in (17, 28):
        for b in (7, 9):
            _, s = next(regen.produce(q, b))
            data[f"{PROFILE}{q}B{b}"] = rewrite_profile(s)
    return data


def stages(q: int) -> list[columns.Run]:
    if q not in (*columns.LOADS, *EXTRA):
        raise ValueError(f"unsupported load {q}")
    return [columns.load(q, b) for b in columns.BLOCKS]


def data_for(loads) -> dict[str, str]:
    return {r.filename: r.replacement() for q in loads for r in stages(q)}


def comparisons(loads) -> dict[str, str]:
    return {f"{PILOT}Audit{q}.lean": columns.comparisons(q, stages(q)) for q in loads}


def pilot() -> dict[str, str]:
    run = "Run17B10"
    return {
        LOW + "Vector": vector(),
        LOW + "Compact": original("Compact"),
        LOW + "Trim": original("Trim"),
        "Uniform2754ChainColumns": (ROOT / "Uniform2754ChainColumns.lean").read_text(encoding="utf8"),
        "Uniform2754SmallRegenerate": (ROOT / "Uniform2754SmallRegenerate.lean").read_text(encoding="utf8"),
        PROFILE + "17B9": profiles()[PROFILE + "17B9"],
        LOW + run: columns.load(17, 10).replacement(),
        **{LOW + run + end: original(run + end) for end in ("W", "X0", "X4")},
    }


def duplicate_tables() -> dict[str, str]:
    """Remove duplicate clauses, then reinsert from the profile and compare every byte."""
    profile = original("Profile17B9")
    result = {}
    for name, table, count in (("Matrix", "low", 96), ("Upper", "high", 90)):
        s = original(name)
        start = s.index("  | ")
        stop = s.index("  | _,_,_")
        part = profile[profile.index("def " + table + " "):]
        clauses = part[part.index("  | "):part.index("  | _,_,_")]
        if clauses.count("  | ") != count or s[:start] + clauses + s[stop:] != s:
            raise ValueError(f"{name} no longer duplicates {table}")
        result[name] = s[:start] + clauses + s[stop:]
    return result


def emit(out: Path, mode: str, loads: list[int]) -> tuple[dict[str, str], list[Path]]:
    if mode == "pilot":
        files = {name + ".lean": s for name, s in pilot().items()}
    elif mode == "vector":
        files = {LOW + "Vector.lean": vector()}
    elif mode == "audit":
        files = comparisons(loads)
    elif mode == "columns":
        files = data_for(loads)
    elif mode == "combo":
        files = {n + ".lean": s for n, s in pilot().items() if "Run17" not in n}
        files.update({n + ".lean": s for n, s in profiles().items()})
        files.update(data_for(loads))
    else:
        raise ValueError(mode)
    out.mkdir(parents=True, exist_ok=True)
    for name, s in files.items():
        with (out / name).open("xb") as f:
            f.write(s.encode("utf8"))
    for name, s in files.items():
        if (out / name).read_bytes() != s.encode("utf8"):
            raise ValueError(f"written file differs: {name}")
    return files, [out / n for n in files]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new or empty directory")
    parser.add_argument("--mode", default="vector",
                        choices=("vector", "pilot", "audit", "columns", "combo"))
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--load", type=int, action="append", choices=range(7, 29),
                        help="select loads, default 22 through 27")
    subset.add_argument("--all-loads", action="store_true", help="include all CH12 loads too")
    parser.add_argument("--check", choices=("emitted", "rows", "full"))
    args = parser.parse_args()
    out = args.out.resolve()
    if out == ROOT or (out.exists() and (not out.is_dir() or any(out.iterdir()))):
        parser.error("--out must be a separate new or empty directory")
    if args.mode in ("vector", "pilot") and (args.load or args.all_loads):
        parser.error("load selection requires audit, columns or combo")
    if args.check in ("rows", "full") and args.mode not in ("columns", "combo"):
        parser.error("rows and full require columns or combo")
    duplicate_tables()
    loads = list(range(7, 29)) if args.all_loads else sorted(set(args.load or EXTRA))
    files, plan = emit(out, args.mode, loads)
    print(len(files), "files,", sum(len(s.encode("utf8")) for s in files.values()),
          "bytes, both duplicate tables checked", flush=True)
    if args.check in ("rows", "full"):
        # Every profile and generator in the combo precedes every regenerated stage.
        new = {n: s for n, s in files.items() if n.startswith(columns.PREFIX)}
        prereqs = [p for p in plan if p.name not in new]
        if args.mode == "combo" and args.check == "full":
            # Rebuild all profile certificates and the two equality lemmas
            # against the fresh imports before reaching RunQDone.
            prereqs.extend(ROOT / f"{PROFILE}{key}.lean" for key in replay.keys())
            prereqs.extend(ROOT / f"{LOW}{suffix}.lean" for suffix in ("CompactEq", "TrimEq"))
        plan = prereqs + columns.plan(out, new, loads, args.check)
    if args.check:
        columns.verify(out, plan)


if __name__ == "__main__":
    main()
