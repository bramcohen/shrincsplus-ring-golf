import Alias29ContactsPairInnerCalc
import Alias29ContactsPairTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts FastPairs
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000

def innerCell (k r : ℕ) (d : Bool) :=
  ∑ i : Column, PhysicalRanks.uniform i * ∑ m : Masks.Mask, Masks.sign m *
    (PhysicalRanks.price (oneKey i m) 1 0 ^ k * PhysicalRanks.price (oneKey i m) 0 (1/6) ^ r *
      fixedAvoid d false i m)
theorem bothQuiet (i : Column) (m : Masks.Mask) :
    fixedAvoid true false i m + fixedAvoid false false i m =
    ((centerAt i m 1024 + centerAt i m 1025 : ℕ) : ℚ)/1020 := by
  have e (d : Site) := congrArg (fun n : ℕ => (n:ℚ)) (siteTotal i m d)
  simp only [Nat.cast_add,Nat.cast_ofNat] at e
  rw [fixedAvoid,fixedAvoid,show pairSite 0 true false=1024 from rfl,
    show pairSite 0 false false=1025 from rfl,Nat.cast_add]
  linarith only [e 1024,e 1025]

theorem innerFormula (k r : ℕ) :
    (innerCell k r true + innerCell k r false)/2 =
    (evalInner (FastPairs.mono k r) 165 : ℚ) / (2080800 * 1020^k * 6120^r) := by
  rw [innerCell,innerCell,innerSigned,←sum_add_distrib,sum_div,sum_div]
  apply sum_congr rfl
  intro i _
  rw [←mul_add,←sum_add_distrib,mul_sum,sum_div,sum_div]
  apply sum_congr rfl
  intro m _
  rw [←mul_add,←mul_add,bothQuiet,(numSite i m).2.1,(numSite i m).2.2,div_pow,div_pow]
  unfold PhysicalRanks.uniform FastPairs.mono
  push_cast
  ring
#print axioms innerFormula
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
