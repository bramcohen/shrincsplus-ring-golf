import Mathlib.Tactic.Eval
import Alias29PinWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
private def proposeRows (h : Nat) : Nat :=
  ((List.range (2^h)).reverse).foldl (fun (z r : Nat) =>
    (List.range h).foldl (fun (a i : Nat) =>
      let u := endpoint h r i
      let w := if u = (↑(2^h : Nat) : Int) then denom
               else (mass h z r u h + 3) / 4
      a + Nat.shiftLeft w (24 * (h * r + i))) z) 0

def weights1 : ℕ := eval% (proposeRows 1)
theorem check1 : check 1 weights1 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights2 : ℕ := eval% (proposeRows 2)
theorem check2 : check 2 weights2 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights3 : ℕ := eval% (proposeRows 3)
theorem check3 : check 3 weights3 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights4 : ℕ := eval% (proposeRows 4)
theorem check4 : check 4 weights4 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights5 : ℕ := eval% (proposeRows 5)
theorem check5 : check 5 weights5 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights6 : ℕ := eval% (proposeRows 6)
theorem check6 : check 6 weights6 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights7 : ℕ := eval% (proposeRows 7)
theorem check7 : check 7 weights7 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
def weights8 : ℕ := eval% (proposeRows 8)
theorem check8 : check 8 weights8 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  fin_cases n <;> decide +kernel
#print axioms check1
#print axioms check2
#print axioms check3
#print axioms check4
#print axioms check5
#print axioms check6
#print axioms check7
#print axioms check8
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
