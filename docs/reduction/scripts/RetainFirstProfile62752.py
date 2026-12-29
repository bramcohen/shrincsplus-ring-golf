"""Generate the first unpooled price profile and the three tariff targets."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainColdJoin62752 import fee, joined


def show(name, kind, data):
    print(f"def {name} : List ({kind} × Nat) := [")
    print(",\n".join(f"  (({','.join(map(str, key))}),{value})" for key, value in data))
    print("]\n")


def main():
    with redirect_stdout(StringIO()):
        req = [((0, 15, 0, 6, 0, p, 0, p, d), fee(0, 15, 0, 6, 0, p, 0, p, d))
               for p in range(7) for d in range(7-p)]
        rows = joined(0, 0, 0, 0, 0, 0)
    assert {key[-1] for key, z in req if z} == {5, 6}
    assert len(rows) == sum(bool(z) for _, z in req) == 3
    show("testCharges", "Request", req)
    show("coldRows", "ColdJoin.Key", sorted(rows.items(), key=lambda item:
         item[0][0] + 4 * (item[0][1] + 32 * item[0][2])))


if __name__ == "__main__":
    main()
