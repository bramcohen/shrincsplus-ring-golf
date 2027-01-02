"""Exercise the source transforms and emit a Lean smoke test on stdout."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "generators")]
from decl_shake import parse_module, shake
from MinSyntaxR1 import minify_source, short_name_gen, short_ns_gen


def fragment(targets, name):
    source = f"""namespace Ghost
def orphan : Nat := 42
end Ghost
open {targets} in
def {name} : Nat := 1
"""
    graph = {"Fixture": parse_module("Fixture", source)}
    return shake(graph, ["Fixture"], [name])["emitted"]["Fixture"]


def main():
    snippets = []
    for i, targets in enumerate(("Ghost", "Nat Ghost", "Ghost Nat", "Nat")):
        result = fragment(targets, f"result{i}")
        assert "orphan" not in result
        assert [s for s in result.splitlines() if s.startswith("open ")] == (
            [] if i == 0 else ["open Nat in"])
        snippets.append(result)
    for gen in (short_name_gen, short_ns_gen):
        assert not {"GL", "bif", "mut", "to"}.intersection(gen(set()))

    for expr, boundary in (("0 ≤ s", "≤ s"), ("0 ≤ m", "≤ m"), ("0 ≤ i", "≤ i"),
                           ("0 ≤ if", "≤ if"), ("A → g", "→ g"), ("A → [", "→ ["),
                           ("Type * x", "Type *")):
        assert boundary in minify_source(expr, {})
    for op, val in (("→", "A[i]"), ("→", "Coe"), ("→", "qᵢ"),
                    ("→", "SL[x]"), ("=", "o[x]"), ("=", "O[x]")):
        assert op + " " + val in minify_source("x " + op + " " + val, {})
    for expr in ("x → Set", "x → List", "x = out", "x → b"):
        assert minify_source(expr, {}).strip() == expr.replace(" ", "")
    assert "≤ s" in minify_source("0 ≤ value", {"value": "s"})
    assert minify_source("0 ≤ x + 1", {}) == "0≤x+1\n"

    print("import Mathlib")
    print("namespace PackSyntax")
    for snippet in snippets:
        print(snippet, end="")
    print(minify_source("""example (s : ℚ) (h : 0 ≤ s) : 0 ≤ s := h
example (m i : ℕ) (h : m ≤ i) : m ≤ i := h
example (j k d c : ℕ) : 0 ≤ if j = k then d else c := Nat.zero_le _
""", {}), end="")
    records = minify_source("""structure PairFields where
  left : Nat
  right : Nat

def packedPair (n : Nat) : PairFields :=
  { left := n
    right := n + 1 }

def updatedPair (p : PairFields) : PairFields :=
  { p with left := 1
           right := 2 }
""", {})
    assert " { left:=n\n   right:=n+1 }" in records
    assert " { p with left:=1\n          right:=2 }" in records
    print(records, end="")
    print("end PackSyntax")


if __name__ == "__main__":
    main()
