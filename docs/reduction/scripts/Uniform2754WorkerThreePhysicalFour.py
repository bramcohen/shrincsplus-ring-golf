"""Check the common physical sum and evaluate the signed prefix bill at load nine."""

import argparse
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeFourReceipt import FIX, git, source, direct_prices
from Uniform2754WorkerThreeWalkSum import check_logs, read_prices
from Uniform2754WorkerThreeWarm import EXCESS, FIRST

MAIN = "57fda330fb0119e10091108803336117346a144e"
ROOTS = ("Alias29ContactsPartition", "Alias29ContactsBill", "Alias29Balance",
         "Alias29Normalize", "Alias29HeavySum")
PROOF = "Uniform2754ChainWarmProof"
RIM = "Uniform2754ChainRim"
SHIFT = "Uniform2754ChainRadiusProofJointShift"
RATE = "Uniform2754OrdinaryHistoryDrawPrecise"
UNIT = 10**9


def tree(rev):
    result = {}
    for line in git("ls-tree", "-r", rev, "--", "src").splitlines():
        meta, name = line.split("\t")
        if name.endswith(".lean"):
            module = name[4:-5].replace("/", ".")
            assert module not in result, module
            result[module] = meta.split()[2]
    return result


def same_inputs():
    main, warm = tree(MAIN), tree(FIX)
    for name in ("lean-toolchain", "lake-manifest.json"):
        assert git("show", MAIN + ":" + name) == git("show", FIX + ":" + name)
    seen = set()
    todo = list(ROOTS)
    external = set()
    # Read each shared blob once. Reject unfamiliar imports in the pinned sources.
    with subprocess.Popen(["git", "-C", HERE, "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            if name not in main:
                assert name not in warm and name.partition(".")[0] in {"Std", "Mathlib", "VCVio"}, name
                external.add(name)
                continue
            assert main[name] == warm[name], name
            seen.add(name)
            proc.stdin.write((main[name] + "\n").encode())
            proc.stdin.flush()
            key, kind, size = proc.stdout.readline().split()
            assert key.decode() == main[name] and kind == b"blob"
            body = proc.stdout.read(int(size)).decode()
            assert proc.stdout.read(1) == b"\n"
            for line in body.splitlines():
                line = line.partition("--")[0].strip()
                if re.match(r"(?:(?:public|private|meta)\s+)*import\b", line):
                    match = re.fullmatch(r"import\s+([\w.']+)", line)
                    assert match, (name, line)
                    todo.append(match[1])
        proc.stdin.close()
        assert proc.wait() == 0
    assert len(seen) == 1238 and "Alias29ContactsOccurrence" in seen and RATE not in seen
    print("Physical sources with identical blobs", len(seen), "external imports", len(external))
    for name in ("Uniform2754FinalOccurrence21", "Uniform2754FinalLoads21",
                 "Uniform2754ChainPhysicalInvoiceSplit", "Uniform2754ChainPhysicalInvoiceBudget",
                 SHIFT + "Deck", SHIFT + "Joined", SHIFT + "LightJoined", SHIFT + "Forecast"):
        assert main[name] == warm[name], name
    forecast = SHIFT + "Forecast"
    local = HERE.parents[2] / "src" / (forecast + ".lean")
    assert local.read_text(encoding="utf-8") == source(MAIN, forecast)
    assert "none,none => basicWeight v 1" in source(MAIN, RATE)
    assert "none,none => Warm.basicWeight v 1" in source(FIX, RATE)
    assert "selected : Current := fun _ _ _ => rfl" in source(FIX, RIM + "WarmSelected")
    print("Same two retained definitions, different no-ticket prices")


def prefix():
    prices, delta = direct_prices()
    caps = [p - d for p, d in zip(prices, delta, strict=True)]
    funded = source(FIX, PROOF + "AfterNine")
    value, = re.findall(r"afterNine : Funded 9 \((\d+)/10\^9\)", funded)
    paid_prefix = int(value)
    assert paid_prefix == sum(prices[:9]) + sum(caps[9:])
    tail = source(FIX, PROOF + "CompleteWarm")
    assert re.findall(r"exact L(\d+)\.load(\d+)\b", tail) == [(str(q), str(q)) for q in range(10, 29)]
    adjusted = [0] * 9 + delta[9:]
    for i in range(9, 28):
        assert caps[i] + adjusted[i] == prices[i]
    assert sum(caps[9:]) == 930_481_044_555
    assert sum(prices[9:]) == 952_579_650_540
    result = paid_prefix + sum(adjusted)
    assert result == sum(prices) == 958_914_184_783
    print("Funded 9, signed adjustment from 10, direct", paid_prefix, sum(adjusted), result)
    return result


def totals(direct, prices):
    first = [sum(prices[q]) for q in range(3, 6)]
    assert first == [20, 630, 16156]
    rest = sum(sum(prices[q]) for q in range(6, 29))
    paid = sum(FIRST) + sum(EXCESS)
    assert sum(first) == 16806 and paid == 1_382_519_568
    assert rest == 103_713_886_858
    print("Terminal at 3-5, paid at 3-5, terminal at 6-28", sum(first), paid, rest)
    for small, target in ((sum(first), 9_620_964_522_153), (paid, 9_622_938_094_936)):
        terminal = small + rest
        f = direct + terminal
        room = 1_069_202_906_000 - f
        retained = f + 123_000_000
        assert room > 0
        low = Fraction(retained + 9_199_000_000, UNIT) + Fraction(2_132_570_680 + 1_139_739_434, 2**20)
        repair = Fraction(5713 * 2_786_815_191, 4379 * 10**6) + Fraction(5713, 4002) * low
        ceiling = -(-repair * UNIT // 1)
        assert ceiling == target
        assert Fraction(ceiling - 1, UNIT) < repair <= Fraction(ceiling, UNIT)
        print("Terminal, F, retained, room, M1 ceiling", terminal, f, retained, room, ceiling)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="*", type=Path, help="Walk and HighWalk transcripts")
    args = parser.parse_args()
    same_inputs()
    prices, _ = read_prices()
    if args.logs:
        check_logs(args.logs, prices)
    totals(prefix(), prices)


if __name__ == "__main__":
    main()
