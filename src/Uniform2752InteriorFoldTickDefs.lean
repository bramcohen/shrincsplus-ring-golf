import Mathlib.Tactic.Eval
import Uniform2752InteriorFoldCases

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §5.4 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the per-case tick
check in natural numbers. A row is `(triple, e, j, X, ticks)`; `xOf rs c` and `tOf rs c` read the
first row with key `c` (`0` if none). `tick_of_nat`: if `W k q = a/b` with `b > 0` and
`a · X ≤ ticks · b · u^q · 2^200` in `ℕ`, then `W k q · (X / (u^q · 2^200)) ≤ ticks`, the hypothesis
`hT` of `hcs_of_cases`. No hypotheses beyond those displayed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- A tick row: branch, limit, date, numerator `X`, ticks. -/
abbrev TickRow := Bool × ℕ × ℕ × ℕ × ℕ

/-- The key of a row. -/
def TickRow.key (r : TickRow) : Bool × ℕ × ℕ := (r.1, r.2.1, r.2.2.1)

/-- The numerator of case `c`. -/
def xOf (rs : List TickRow) (c : Bool × ℕ × ℕ) : ℕ :=
  match rs.find? (fun r => r.key == c) with
  | some r => r.2.2.2.1
  | none => 0

/-- The ticks of case `c`. -/
def tOf (rs : List TickRow) (c : Bool × ℕ × ℕ) : ℕ :=
  match rs.find? (fun r => r.key == c) with
  | some r => r.2.2.2.2
  | none => 0

theorem tick_of_nat (k : Fin 3) (q : ℕ) {a b x t : ℕ} (hb : 0 < b)
    (hW : W k q = (a : ℚ) / b) (h : a * x ≤ t * b * ((16 * 2^k.val)^q * 2^200)) :
    W k q * ((x : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ t := by
  rw [hW]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd : (0 : ℚ) < (16 * 2^k.val : ℚ)^q * 2^200 := by positivity
  have h' : (a : ℚ) * x ≤ t * b * ((16 * 2^k.val : ℚ)^q * 2^200) := by exact_mod_cast h
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hb' hd)]
  linarith only [h']

end InteriorFold
end

namespace InteriorFold
private def b90Nat (s : String) : Nat :=
  s.foldl (fun acc c =>
    let n := c.toNat
    let d := if n > 92 then n - 38 else if n > 44 then n - 37 else n - 35
    acc * 89 + d) 0

def decodeTickRows (s : String) : List TickRow :=
  (s.splitOn " ").filterMap fun tok =>
    match tok.splitOn "," with
    | [b, e, j, x, t] => some (b == "1", b90Nat e, b90Nat j, b90Nat x, b90Nat t)
    | _ => none
end InteriorFold
end Short2755.Primary.RootGame.Alias29.Reentry
