import Uniform2754LightCost

/-! UNTESTED. The allocation is indexed by load, stage and width.
Load three has no stage-seven charge. Round only after adding one load. -/
namespace Uniform2754.LightRowPlan
open Uniform2754.LightCost

abbrev Rows := Nat → Fin 3 → Nat

def total (q : Nat) (a : Rows) :=
  ((List.range (if q = 3 then 21 else 24)).map fun j =>
    a (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum

def cap (q : Nat) (a : Rows) := (total q a + 10^6 - 1) / 10^6

theorem cap_le (q : Nat) (a : Rows) (c : Nat) :
    cap q a ≤ c ↔ total q a ≤ c * 10^6 := by
  unfold cap
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : 0 < 10^6), Nat.succ_mul]
  omega

def check (a : Nat → Rows) :=
  decide (cap 3 (a 3) + sumTo (fun j => cap (3+j+1) (a (3+j+1))) 25 ≤ 117578906000)

#print axioms cap_le
end Uniform2754.LightRowPlan
