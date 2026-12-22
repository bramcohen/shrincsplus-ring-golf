"""Generate the occupancy bases for the fitted ticket chain."""
import argparse
from hashlib import sha256
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "data"
NAME = "Uniform2754LightBaseMenus"
NS = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam."
      "PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BaseMenus")
SCALE = 1 << 24


def indices():
    for q in range(7, 29):
        for b in range(7, 0, -1):
            for i in ([-1] if b >= 5 else range(3)):
                yield q, b, i


def coefficient(s):
    # Use the exact dyadic value after exp, independent of the local math library.
    n, d = float.fromhex(s).as_integer_ratio()
    if n <= 0:
        raise ValueError("Expected a positive fitted slope")
    return (n*SCALE + d-1) // d


def read_rows():
    lines = (DATA / "base_menus/slopes.txt").read_text().splitlines()
    rows = {}
    for key, line in zip(indices(), lines, strict=True):
        q, b, i, *fields = line.split()
        if (int(q), int(b), int(i)) != key or len(fields) != 24:
            raise ValueError(f"Expected 24 slopes for {key}")
        rows[key] = list(map(coefficient, fields))
    return rows


def pack(row, bits):
    word = sum(v << (bits*j) for j, v in enumerate(row))
    if any((word >> (bits*j)) % (1 << bits) != v for j, v in enumerate(row)):
        raise ValueError("Packing mismatch")
    return word


def render(rows):
    bits = max(v.bit_length() for row in rows.values() for v in row)
    lines = ["import Uniform2754T2Sources", "", "namespace " + NS, ""]
    for q in range(7, 29):
        lines.append(f"private def load{q} : Nat → Nat → Nat")
        for m in range(7):
            b = 7-m
            for i in ([-1] if b >= 5 else range(3)):
                word = pack(rows[q, b, i], bits)
                width = "_" if i == -1 else str(i)
                lines.append(f"  | {m}, {width} => 0x{word:x}")
        lines.extend(["  | _, _ => 0", ""])
    lines.append("private def stage : Nat → Nat → Nat → Nat")
    lines.extend(f"  | {t} => load{t+1}" for t in range(6, 28))
    lines.extend(["  | _ => fun _ _ => 0", "",
                  "/-- Load t+1, width 16*2^i, terminal stage first. Loads below seven use unit slopes. -/",
                  "def base (t : Fin 28) (i : Fin 3) (m : Nat) : Menu := fun g j =>",
                  "  if 6 ≤ t.val ∧ m < 7 ∧ g < 6 ∧ j < 4 then",
                  f"    (stage t.val m i.val >>> ({bits} * (4*g+j))) % 2^{bits}",
                  f"  else {SCALE}", "", "end " + NS, ""])
    return "\n".join(lines).encode()


def generate(dest):
    data = render(read_rows())
    manifest = (DATA / (NAME + ".sha256")).read_text()
    if manifest != f"{sha256(data).hexdigest()}  {NAME}.lean\n":
        raise ValueError("Unexpected base menu digest")
    dest.mkdir(parents=True, exist_ok=True)
    (dest / (NAME + ".lean")).write_bytes(data)
    print(f"Verified {NAME}.lean, {len(data)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
