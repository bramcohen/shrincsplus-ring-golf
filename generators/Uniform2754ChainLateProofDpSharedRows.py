"""Check the weighted tariff envelopes and combine them with shared plan bounds."""
import argparse
from pathlib import Path

NS = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple."
      "Repair.Lag.Physical.Late.Rows")
FAST = ("Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource."
        "LateCount.Full.Alive.Prefix.Exact.Weighted.Fast")
PREFIX = "Uniform2754ChainLateProofDpShared"
OPTIONS = """set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
"""


def read(path):
    rows = {}
    for line in path.read_text().splitlines():
        j, k, n, m, u, h, z, top, bot, cap, ticks = map(int, line.split())
        if (j, k, n) in rows or not n <= m <= 28 or min(u, h, z) < 4096:
            raise ValueError(f"Invalid plan for {(j, k, n)}")
        if bot <= 0 or min(top, cap, ticks) < 0:
            raise ValueError(f"Invalid price for {(j, k, n)}")
        rows[j, k, n] = m, u, h, z, top, bot, cap, ticks
    expected = {(j, k, n) for j in range(32, 40) for k in range(3)
                for n in range(10 if j <= 34 else 9 if j == 35 else 11, 29)}
    if rows.keys() != expected:
        raise ValueError("Unexpected or missing projection keys")
    return rows


def generate(path, out, pilot):
    rows = read(path)
    out.mkdir(parents=True, exist_ok=True)
    imports = {"Uniform2754ChainLateProofDpSharedCharge", "Uniform2754ChainLateProofDpSharedTotal"}
    checks, plans, cases = {}, {}, []
    total = 0
    for (j, k, n), (m, u, h, z, top, bot, cap, ticks) in sorted(rows.items()):
        if pilot and (j, k) != (32, 2):
            continue
        total += ticks
        label = f"R{j}K{k}N{n}"
        plan = f"ShareR{j}K{k}N{m}"
        module = PREFIX + f"Check{j}K{k}"
        imports.add(module)
        plans.setdefault(module, set()).add("Uniform2754LateWeighted" + plan)
        # The bound theorem supplies its own ceiling as an implicit argument.
        checks.setdefault(module, []).append(f"""
def paid{label} : SharedCharge :=
  checkedPayment {j} {k} {n-1} {u} {h} {z} {top:#x} {bot:#x} {ticks}
    {plan}.bound{n} (by decide) (by decide +kernel)
""")
        cases.append(f"  | {j}, {k}, {n-1} => some paid{label}\n")
    for module, proofs in checks.items():
        (out / (module + ".lean")).write_text(
            "import Uniform2754ChainLateProofDpSharedCharge\n"
            + "".join(f"import {name}\n" for name in sorted(plans[module]))
            + f"\nnamespace {NS}\nopen {FAST}\nnoncomputable section\n"
            + OPTIONS + "".join(proofs) + f"\nend\nend {NS}\n")
    body = "".join(f"import {name}\n" for name in sorted(imports))
    body += f"\nnamespace {NS}\nnoncomputable section\n" + OPTIONS
    if pilot:
        body += "\n#print axioms paidR32K2N28\n"
    else:
        body += """
def sharedRows : SharedCharges := fun j k i =>
  match j.val, k.val, i.val with
""" + "".join(cases) + f"""  | _, _, _ => none

theorem sharedComplete : SharedComplete sharedRows := by decide +kernel

theorem sharedSum : sharedTotal sharedRows = {total} := by decide +kernel

theorem weightedProjection : pooled projected ≤ {total} := by
  have h := sharedProjection sharedRows sharedComplete
  rw [sharedSum] at h
  exact_mod_cast h

#print axioms weightedProjection
"""
    name = PREFIX + ("Pilot" if pilot else "Rows")
    (out / (name + ".lean")).write_text(body + f"end\nend {NS}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prices", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    generate(args.prices, args.output, args.pilot)
