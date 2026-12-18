"""Build only the grouped P1 replacement cone and compare named exports with old artifacts."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

import Uniform2754ChainFootprintReplay as overlay
from Uniform2754ChainFootprintPanels import check_result
from Uniform2754ChainStorePackEmit import require

ROOT = Path(__file__).resolve().parent
PROBE = ROOT / "Uniform2754ChainFootprintReplay.lean"
P = overlay.P
FINAL = "Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow"
COMPACT = "Alias29.PairLite.Tape.P1.Compact"


def plan(loads: list[int], opening_only: bool, stock_opening: bool):
    files = overlay.runs.ordered(overlay.runs.overlay(), complete=True)
    files = overlay.shared_low(overlay.grouped(files, 9))
    if not stock_opening:
        files = overlay.shared_opening(files)
    todo, tests = set(), []
    for q in loads:
        stem = f"{P}{q}B2"
        if opening_only:
            names = [stem + f"At{w}" for w in (16, 32, 64)] if stem + "At16" in files else [stem + "Open"]
            roots = [f"{COMPACT}.Run{q}B2.at{w}" for w in (16, 32, 64)]
        else:
            names = [f"{P}{q}Done"]
            roots = [f"{FINAL}.replay{q}"]
        todo.update(names)
        tests.append((q, names, roots))
    for name in reversed(files):
        if name in todo:
            todo.update(m for m in overlay.split(files[name])[0] if m in files)
    selected = {n: s for n, s in files.items() if n in todo}
    require(set(selected) == todo, "missing target")
    return selected, tests


def measure(name: str, args: list[str], folder: Path, env: dict[str, str], src: Path) -> None:
    log = folder / (name + ".log")
    start = time.monotonic()
    with log.open("xb") as f:
        p = subprocess.Popen(args, env=env, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    metrics = dict(job=name, sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                   wall_s=round(time.monotonic() - start, 4), user_s=usage.ru_utime,
                   sys_s=usage.ru_stime, exit=p.returncode, system=platform.system(),
                   arch=platform.machine(), method="wait4",
                   peak_rss_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))
    with (folder / "runs.jsonl").open("a", encoding="utf8") as f:
        print(json.dumps(metrics), file=f)
    print(name, metrics["wall_s"], "s", metrics["peak_rss_bytes"], "B", flush=True)
    result = subprocess.CompletedProcess(args, p.returncode, log.read_bytes(), b"")
    check_result(name, result)


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("loads", type=int, nargs="+", choices=overlay.runs.LOADS)
    cli.add_argument("--out", type=Path, help="new or empty work directory")
    cli.add_argument("--cache", type=Path, default=ROOT.parents[3] / ".build")
    cli.add_argument("--reference", type=Path, help="original oleans, defaults to --cache")
    cli.add_argument("--plan", action="store_true", help="show needed modules and theorem names only")
    cli.add_argument("--opening-only", action="store_true", help="end at the three opening checks")
    cli.add_argument("--stock-opening", action="store_true", help="use the original opening proof")
    cli.add_argument("--closed", action="store_true", help="include imported dependencies on replay")
    cli.add_argument("--setup", type=Path, help="optional setup JSON indexing external libraries only")
    args = cli.parse_args()
    files, tests = plan(list(dict.fromkeys(args.loads)), args.opening_only, args.stock_opening)
    print("Build", *files, sep="\n  ")
    for q, names, roots in tests:
        print("Compare", q, ",".join(names), *roots, flush=True)
    if args.plan:
        return
    if not args.out or sys.platform not in ("linux", "darwin"):
        cli.error("use --out in the project Lean environment on Linux or macOS")
    cache = args.cache.resolve()
    ref = (args.reference or cache).resolve()
    for _, names, _ in tests:
        for name in names:
            require((ref / (name + ".olean")).is_file(), f"missing reference for {name}")
    setup = json.loads(args.setup.read_text(encoding="utf8")) if args.setup else None
    if setup is not None:
        require(not (set(files) & setup["importArts"].keys()), "setup shadows new modules")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "expected an empty output directory")
    lib = out / "lib"
    lib.mkdir()
    env = os.environ.copy()
    paths = [str(lib), str(cache)]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    threads = int(env.get("UNIFORM_LEAN_THREADS", "4"))
    require(threads > 0, "invalid thread count")
    lean = ["lean", "-j", str(threads)]
    for name, body in files.items():
        src = out / (name + ".lean")
        with src.open("xb") as f:
            f.write(body.encode())
        obj = lib / (name + ".olean")
        cmd = [*lean, "-DautoImplicit=false", "-R", str(out), "-o", str(obj)]
        if setup is not None:
            setup["name"] = name
            index = out / "setup.json"
            index.write_text(json.dumps(setup, separators=(",", ":")), encoding="utf8")
            cmd.append(f"--setup={index}")
        measure(name, [*cmd, str(src)], out, env, src)
        require(obj.is_file(), "missing output for " + name)
    for q, names, roots in tests:
        group = ",".join(names)
        cmd = [*lean, "--run", str(PROBE), str(args.setup.resolve()) if args.setup else "-",
               str(lib), group]
        if args.closed:
            cmd.append("--closed")
        measure(f"Compare{q}", [*cmd, "--compare", str(ref), group, *roots], out, env, PROBE)


if __name__ == "__main__":
    main()
