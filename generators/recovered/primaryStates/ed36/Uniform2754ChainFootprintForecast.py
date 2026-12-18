"""Estimate complete CompactJob source for the 116 staged plans and compare completed jobs."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path

import Uniform2754ChainFootprintCaps as caps
from Uniform2754ChainStorePackEmit import require

PLANS_SHA256 = "fa4268525633e1147a07f7cf27df2fc64f707e790a7f9079dff03ee6a96766fe"


def schedule() -> list[tuple[int, int, int]]:
    """Return the low and high loads and step size in staged plan order."""
    spans = [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 12),
             (13, 15), (16, 19), (20, 23), (24, 28), (29, 34), (35, 40), (41, 45),
             (46, 50), (51, 54), (55, 57)]
    return [(lo, hi, {10: 16, 11: 24}.get(lo, 32))
            for lo, hi in spans for _ in range(12 if 7 <= lo <= 11 else 4)]


def inflate(v: int) -> int:
    return (v >> 9) << (v & 511)


def forecast(inputs: dict[str, str]):
    """Keep staged sources separate. Never install a predicted job in a source tree."""
    require(set(inputs) == {f"{caps.PREFIX}{i}K16" for i in range(116)}, "unexpected staged jobs")
    for i, (lo, hi, step) in enumerate(schedule()):
        job = f"{caps.PREFIX}{i}K16"
        ns = f"Uniform2754.PackedHistory.Sweep.Job{i}K16"
        text = inputs[job]
        top = 2048-lo
        sides = []
        for m in caps.FIELD.finditer(text):
            n = int(m[3], 16)
            require(16*(top-1) < n.bit_length() <= 16*top and int(m[2]) == len(sides), "bad sides")
            sides.append([1 << 448] + [inflate((n >> (16*j)) & 65535) for j in reversed(range(top))])
        require(len(sides) == 1 + int(7 <= lo <= 9), "unexpected cap count")
        yield job, "plan", text

        def proof(name: str, goal: str) -> str:
            return (f"import {job}\nnamespace {ns}\nset_option maxHeartbeats 18000000\n"
                    "set_option maxRecDepth 60000\nset_option exponentiation.threshold 4000000\n"
                    f"theorem {name} : {goal} := by decide +kernel\n#print axioms {name}\nend {ns}\n")

        for s in range(len(sides)):
            for first in range(0, top, step*16):
                b = first // step
                goal = f"piece plan{s} 16 {b} caps{s} = true"
                yield job+f"S{s}B{b}", "piece", proof(f"part{s}_{b}", goal)
        for j in range(lo, hi+1):
            n = 2048-j
            target = sum(sides[0][k]*sides[-1][n-k] for k in range(n+1))
            goal = f"product {top} 16 caps0 caps{len(sides)-1} {n} {n+1} = {target:#x}"
            yield job+f"P{j}", "product", proof(f"dot{j}", goal)


def size(data: dict[str, str]) -> int:
    return sum(len(s.encode("utf8")) for s in data.values())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plans", type=Path, default=caps.ROOT / "Uniform2754ChainRepairCompactPlans.jsonl")
    parser.add_argument("--jobs", type=Path, default=caps.ROOT, help="compare all existing job sources")
    parser.add_argument("--job-checks", action="store_true", help="also estimate shared theorem framing")
    args = parser.parse_args()
    require(sha256(args.plans.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == PLANS_SHA256,
            "staging data changed")
    plans = caps.corpus(args.plans)
    counts = Counter()
    raw = {}
    for name, kind, data in forecast(plans):
        require(name not in raw, "duplicate forecast")
        raw[name] = data
        counts[kind] += 1
    require(counts == {"plan": 116, "piece": 680, "product": 268}, "incomplete forecast")
    actual = {p.stem: p.read_text(encoding="utf8") for p in args.jobs.glob(caps.PREFIX + "*.lean")}
    for n, s in actual.items():
        require(raw.get(n) == s, f"unexpected source {n}")
    converted = caps.overlay(plans)
    helper = converted.pop(caps.HELPER)
    base = {**raw, **converted}
    tools = {caps.HELPER: helper}
    if args.job_checks:
        import Uniform2754ChainFootprintJobs as checks
        base = checks.overlay(base)
        tools[checks.HELPER] = base.pop(checks.HELPER)
    print("Compared", len(actual), "existing files,", size(actual), "bytes")
    if actual:
        print("After overlay including helpers", size(tools) + sum(len(base[n].encode()) for n in actual))
    print("Forecast files", len(raw), dict(counts))
    print("Forecast source bytes", size(raw), "after overlay including helpers", size(base)+size(tools))
    print("Size projection only. This command does not run Lean.")


if __name__ == "__main__":
    main()
