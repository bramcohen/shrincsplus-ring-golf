"""Check the price and the shared return and stop PCs at 2752."""
from pathlib import Path
import re

src = Path(__file__).resolve().parents[3] / "src"
def read(name):
    return (src / f"SignLog{name}2752.lean").read_text()

def stop(name, predicate):
    body = re.search(rf"def {predicate} \(s : MachineState\) := (.+)", read(name))
    assert body
    return body.group(1).strip()

assert stop("HT3SliceEntry", "topCut") == stop("IndexedBootRange", "either")
leaf = read("HT3LeafReturned")
assert "609051 4408522852)" in leaf
assert "post v → v.pc = 0x1010" in leaf
top = 609051 + 4408522852
startup = 4 + 1 + 14382 + 1324 + 36154 + 3589 + 30 + 33
assert startup == 55517
assert 4416150000 - startup == 4416094483
assert 4416094483 - top == 6962580
print(f"Top path at most {top} steps, {4416094483 - top} steps spare")
