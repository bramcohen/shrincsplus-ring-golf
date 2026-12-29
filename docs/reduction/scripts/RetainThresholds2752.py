"""Compare integer high-load threshold choices with the reference replay."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import WIDTHS, weight
from Uniform2754WorkerThreeSixPrefix import settings


def main():
    den = 4233566932182983561830534051091732347198977301038435044941933865368420008067072
    common = 13259844660446897677660399132889935970306396484375
    source = Path(__file__).resolve().parents[3] / "src" / "Alias29Pooled.lean"
    banks = [list(map(int, line.split(","))) for line in
             re.findall(r"if k = [012] then \[([0-9, ]+)\]", source.read_text())]
    assert len(banks) == 3
    examined = 0
    for q in range(20, 29):
        for u, a, bank in zip(WIDTHS, (223142400, 86906880, 2649600), banks, strict=True):
            w = common*a*bank[q]
            assert w > 0 and weight(u, q)*den == w
            pair = tuple((10000*den*v+w-1)//w for v in (u**q, 1 << 192))
            assert pair == settings(u, q)
            examined += 1
    print(examined, "threshold pairs")


if __name__ == "__main__":
    main()
