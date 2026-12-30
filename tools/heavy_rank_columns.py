"""Generate the H3 last alphabet certificate using the D1 column format."""

import argparse
import re
import runpy
from pathlib import Path

columns = runpy.run_path(str(Path(__file__).with_name("d1_rank_columns.py")))


def certificate():
    data = columns["table"]("last", 2025)
    assert len(data) == 2025 * 16 * 3
    text = columns["module"](8, data)
    proof = columns["certificate"](8, data)
    text = text.replace("d1_rank_columns.py", "heavy_rank_columns.py")
    names = re.findall(r"(?:private )?theorem (\w+) ", proof)
    assert len(names) == 33
    prints = "\n".join(f"#print axioms {name}" for name in names)
    return text.replace("#print axioms rankLookup8", prints + "\n#print axioms rankLookup8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = columns["SRC"] / "HeavyRankData2752.lean"
    expected = certificate()
    if args.write:
        path.write_text(expected)
    if path.read_text() != expected:
        raise SystemExit("stale last-alphabet certificate")
    print(path.name, 2025 * 16, "entries")


if __name__ == "__main__":
    main()
