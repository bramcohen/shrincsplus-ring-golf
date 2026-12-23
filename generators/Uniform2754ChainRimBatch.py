"""Regenerate, compare, or audit the eleven rank catalogues.

Run from trade2755. By default this compares generated Lean source text.
--write updates the generated modules. --audit additionally checks exact
source hashes in the local Lean run log, including RSS and elapsed CPU.
"""
import argparse, contextlib, hashlib, io, json
from pathlib import Path
from Uniform2754ChainRimHistGen import emitAll


def catalogues():
    for n in (0, 2):
        yield 16, 0, n, 16
        for u in (16, 32, 64):
            yield u, 1, n, 8
        yield 16, 7, n, 2
    yield 16, 8, 1, 2


def modules():
    for u, b, n, step in catalogues():
        name = f"Uniform2754ChainRimHistU{u}B{b}N{n}"
        positions = [] if step == 16 else list(range(0, 16, step))
        for lo in positions + [None]:
            suffix = "" if lo is None else f"At{lo}"
            with contextlib.redirect_stdout(io.StringIO()) as out:
                emitAll(u, b, n, lo, step)
            yield Path(name + suffix + ".lean"), out.getvalue().encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    latest = {}
    if args.audit:
        with open("alias29_lean.jsonl") as rows:
            for row in rows:
                if "Uniform2754ChainRimHistU" not in row:
                    continue
                r = json.loads(row)
                latest[Path(r["source"]).name] = r
    count = failed = 0
    times = []
    for path, expected in modules():
        count += 1
        if args.write:
            path.write_bytes(expected)
        if not path.is_file() or path.read_bytes() != expected:
            print("MISSING or CHANGED", path)
            failed += 1
            continue
        if args.audit:
            r = latest.get(path.name)
            if (not r or r["sha256"] != hashlib.sha256(expected).hexdigest()
                    or r["exit"] or not path.with_suffix(".olean").is_file()):
                print("UNCHECKED", path)
                failed += 1
                continue
            times.append(r)
    print(count - failed, "of", count, "modules matched")
    if times:
        print("CPU seconds", round(sum(t["user_s"] + t["sys_s"] for t in times), 2))
        print("Peak GiB", max(t["peak_rss_bytes"] for t in times) / 2**30)
    raise SystemExit(bool(failed))


if __name__ == "__main__":
    main()

