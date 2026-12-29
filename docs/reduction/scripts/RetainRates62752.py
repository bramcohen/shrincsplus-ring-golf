"""Generate independent price certificates, grouped by front panel."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainCards62752 import NS, requests, header, literal
from RetainColdJoin62752 import fee

ROLLING = "Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling"
TARIFF = "priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6)"
INITIAL = {(0, 7, 0, 5), (0, 11, 0, 5), (0, 15, 0, 5)}


def order():
    return sorted(requests()[2], key=lambda k: (-k[3], k))


def terms(key):
    return sorted(t for t in requests()[3] if t[:4] == key)


def emit_min(index):
    k = order()[index]
    minimum = requests()[2][k]
    prefix = " ".join(map(str, k))
    return f"""theorem minimum{index} (big : Bool) :
    Low.Vanishes {minimum} ((tables 6).front {prefix} big) := by
  have h : ∀ (g : Bool) (a j : Fin {minimum}), j.val ≤ a.val →
      (tables 6).front {prefix} g a.val j.val = 0 := by decide +kernel
  intro a j ha hj
  exact h big ⟨a,ha⟩ ⟨j,by omega⟩ hj

"""


def build_min(chunk):
    keys = order()
    rows = [emit_min(i) for i in range(1, len(keys)) if i//12 == chunk and keys[i] not in INITIAL]
    assert rows
    return header(["RetainPanelFees2752", "RetainTableInputs2752"]) + "".join(rows) + f"end {NS}\n"


def amount(t):
    with redirect_stdout(StringIO()):
        return fee(*t)


def emit_price(index, i, t):
    minimum = requests()[2][t[:4]]
    args = " ".join(map(str, t))
    return f"""theorem price{index}_{i} :
    {TARIFF} {args} = {amount(t)} := by
  rw [← ShortMenu.price_eq 6 {minimum} _ _ _ _ _ _ _ _ _ _ _ (minimum{index} false), ← allInputs]
  decide +kernel

"""


def prices(index, start, stop):
    key = order()[index]
    ts = terms(key)
    assert index and key not in INITIAL and 0 <= start < stop <= len(ts)
    imports = [f"RetainMinimum{index//12:02}62752", "RetainPanelTree62752"]
    return (header(imports) + f"open {ROLLING}\n\n" +
            "".join(emit_price(index, i, ts[i]) for i in range(start, stop)) +
            f"end {NS}\n")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for i, key in enumerate(order()):
            if i and key not in INITIAL:
                print(i, literal(key), requests()[2][key], len(terms(key)))
    elif len(sys.argv) == 2:
        print(build_min(int(sys.argv[1])), end="")
    else:
        print(prices(*map(int, sys.argv[1:])), end="")
