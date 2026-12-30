"""Emit the small standalone 128-panel comparison benchmark."""
from pathlib import Path

src = Path(__file__).resolve().parents[3] / "src/ShrinkCarry2752.lean"
print(src.read_text().split("theorem marked")[0], end="")
print("end ShrinkCarry2752")
print(r"""open ShrinkCarry2752
set_option exponentiation.threshold 12000
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000
set_option profiler.threshold 1
def sample (i : Nat) :=
  let r := 2^144
  let rep := (r^49-1)/(r-1)
  let tilt := (49*r^49-rep*r)/(r-1)
  ((r-i-1)*rep - 2^138*tilt)*r^3
def old (x : Nat) :=
  (List.range 48).all fun j =>
    decide ((x >>> (144*(j+4))) % 2^144 ≤ (x >>> (144*(j+3))) % 2^144)
def fast (x : Nat) := fits 144 48 (x / 2^432) (x / 2^576)
set_option profiler true in
theorem fast_test : (List.range 128).all (fun i => fast (sample i)) = true := by decide +kernel
set_option profiler true in
theorem old_test : (List.range 128).all (fun i => old (sample i)) = true := by decide +kernel
#print axioms fast_test
#print axioms old_test
def bad := sample 7 + 2^(139+144*51)
theorem reject : fast bad = false ∧ old bad = false := by decide +kernel
#print axioms reject
""", end="")
