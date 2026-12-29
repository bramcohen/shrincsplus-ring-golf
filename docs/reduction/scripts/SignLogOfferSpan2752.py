"""Check search fuel and the combined bound for an incoming builder prefix."""
from pathlib import Path
import re


def check():
    src = Path(__file__).resolve().parents[3] / "src"
    rows = (src / "SignLogHeapRows2752.lean").read_text().split("def schedule")[1]
    costs = (src / "SignLogCapBuilder2752.lean").read_text()
    search, full = costs.split("def rowCost")
    for name, credit in (("ht2", 1328199), ("ht1", 1090041), ("ht0", 1100000)):
        row = rows.split("| ." + name + " =>")[1].split("| .")[0]
        sizes = []
        for end, value in re.findall(r"j < (\d+) then \(\d+,(\d+)\)", row):
            sizes.extend([int(value)] * (int(end) - len(sizes)))
        assert sizes[::2] == sizes[1::2]
        count = sum(sizes)
        first = sizes[2]
        work = 11 * sum(v*v for v in sizes[4::2]) + 5120*first + 764*count
        pattern = r"\| \." + name + r" => \((\d+),(\d+)\)"
        blocks, ordinary = map(int, re.search(pattern, search).groups())
        total_b, total_o = map(int, re.search(pattern, full).groups())
        assert blocks == 2*count + credit
        assert ordinary == work + 206*credit + 14*65536
        fuel = 2*count + work + 12244*credit
        lead = total_b - blocks + total_o - ordinary - 3082492
        assert 0 < fuel < 17_000_000_000 and 0 < lead < 100_000_000
        assert lead + fuel < 2**36
        print(name, "builder", lead, "search", fuel, "total", lead+fuel)


if __name__ == "__main__":
    check()
