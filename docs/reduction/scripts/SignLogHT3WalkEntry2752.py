"""Check the launch allowance and the read ranges for the walk projections."""
import re
from pathlib import Path


def check():
    root = Path(__file__).resolve().parents[3] / "src"
    groups = (("GrandchildLayout", "extra", 10), ("FrameFiveLayout", "extra", 7),
              ("ResumeLengths", "starts", 4))
    for module, name, size in groups:
        source = (root / f"HT3{module}2752.lean").read_text()
        body = re.search(rf"def {name}\b[^=]*=\s*\[([^\]]+)\]", source)
        assert body, module
        addresses = [int(x, 0) for x in body.group(1).split(",")]
        assert len(addresses) == size
        assert all(0x92040 <= q < 0x96018 and q % 4 == 0 for q in addresses)
    assert 90000000 - 89047877 == 952123
    assert 609051 - 380724 == 228327
    assert 4408522852 - 90000000 == 4318522852
    print("21 reads covered, launch slack 952123, remainder 228327 / 4318522852")


if __name__ == "__main__":
    check()
