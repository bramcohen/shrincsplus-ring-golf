"""Generate and independently check interval certificates for the path windows.

Run python3 -B tools/incomplete_path_books.py --write to regenerate the Lean file.
"""
from argparse import ArgumentParser
from ast import literal_eval
from incomplete_path_discount_check import ROOT, certificate, total


def pack(values):
    return sum(value << (16*(46-t)) for t, value in values.items())


def source():
    data = (ROOT / "src/Uniform2754IncompletePhaseLossData.lean").read_text()
    yield """import Uniform2754IncompletePathScanProof

/-! Regenerate with python3 -B tools/incomplete_path_books.py --write.
Each row contains the two interval scans for one date. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
open Reentry.Ordinary2754 (cap)
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option Elab.async false"""
    for q in range(4, 29):
        known, previous, intervals, _ = certificate(q)
        a = data.split(f"def T{q} : List (List ℕ) :=")[1].split("]]")[0]
        table = literal_eval(a.strip()+"]]")
        for t in range(1, 46):
            assert table[t-1][:2] == [known[t], previous[t]]
            assert known[t] <= total(q, t)
        yield f"\ndef here{q} : ℕ := {pack(known)}"
        yield f"def prev{q} : ℕ := {pack(previous)}"
        yield f"def scans{q} : List (Steps × Steps) := ["
        yield ",\n".join("  "+str(intervals[i]) for i in range(1, 45))+"]"
        yield f"theorem tested{q} : tested {q} (cap {q}) here{q} prev{q} scans{q} := by"
        yield "  unfold tested"
        yield "  decide +kernel"
    yield "\ndef current : ℕ → ℕ"
    for q in range(4, 29):
        yield f"  | {q} => here{q}"
    yield "  | _ => 0"
    yield """
theorem testedAll (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) :
    ∃ d rows, tested q (cap q) (current q) d rows := by
  interval_cases q"""
    for q in range(4, 29):
        yield f"  · exact ⟨_,_,tested{q}⟩"
    yield """
#print axioms testedAll
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount"""


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = ROOT / "src/Uniform2754IncompletePathBooks.lean"
    expected = "\n".join(source())+"\n"
    if args.write:
        path.write_text(expected)
    assert path.read_text() == expected
    print("1125 level pairs matched and 1100 pairs of interval scans reproduced")
