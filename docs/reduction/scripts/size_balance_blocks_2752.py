"""Price contiguous row ceilings under alternative joint budgets."""
import ast
from fractions import Fraction as Q
import re
import subprocess

PIN = "2a3215ed5da29177fb4c67402fa3bcd2501de380"
MICRO = 10**6
TICKS = 2**20


def read(name):
    return subprocess.check_output(["git", "show", PIN + ":src/" + name + ".lean"]).decode()


def partitions(rows, start):
    # best[j][k] is (extra cost, inclusive ends) for the first j rows.
    best = [{0: (0, ())}]
    for j in range(1, len(rows)+1):
        options = {}
        for i in range(j):
            added = max(rows[i:j]) * (j-i) - sum(rows[i:j])
            for k, (cost, ends) in best[i].items():
                offer = cost + added, ends + (start+j-1,)
                if k+1 not in options or offer < options[k+1]:
                    options[k+1] = offer
        best.append(options)
    return best[-1]


def combine(late):
    best = {0: (0, ())}
    for rows in late:
        offers = {}
        for j, (price, ends) in partitions(rows, 7).items():
            for i, (cost, previous) in best.items():
                offer = cost + price, previous + (ends,)
                if i+j not in offers or offer < offers[i+j]:
                    offers[i+j] = offer
        best = offers
    return best


def main():
    low = ast.literal_eval(read("Uniform2752RetainAssembly").split(
        "def pairTicks : List ℕ :=")[1].split("def pairCap")[0].strip())[2:]
    table = read("LateDirectSixFees").split("def ticks")[1]
    all_late = [ast.literal_eval("[" + row + "]")
                for row in re.findall(r"\| [012] => \[([^\]]+)\]", table)]
    late = [r[6:] for r in all_late]
    assert len(low) == 26 and list(map(len, late)) == [22, 22, 22]
    assert sum(low) == 1016573717 and sum(map(sum, all_late)) == 723140559
    f = sum(low) + 117578906
    l = sum(map(sum, all_late)) + 89609654 + 384789314
    a, b = partitions(low, 3), combine(late)
    prices = sorted((i+j, Q(x, MICRO) + Q(y, TICKS), i, j)
                    for i, (x, _) in a.items() for j, (y, _) in b.items())
    for joint in [Q(2530580843, TICKS), Q(4271, 2)]:
        room = Q(9423, 2) - joint - Q(f, MICRO) - Q(l, TICKS)
        count, price, i, j = next(row for row in prices if row[1] <= room)
        previous = min(v for k, v, _, _ in prices if k == count-1)
        assert previous > room
        print("J", joint, "room", room, "blocks", count, "price", price, "previous", previous)
    print("low", a[i])
    print("late", b[j])
    print("scaled totals", f+a[i][0], l+b[j][0])
    assert f+a[i][0] <= 1250*MICRO and l+b[j][0] <= 1326*TICKS
    assert 1250 + joint + 1326 == Q(9423, 2)


if __name__ == "__main__":
    main()
