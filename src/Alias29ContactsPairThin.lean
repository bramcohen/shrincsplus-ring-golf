import Alias29ContactsPairSignedCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask)
theorem wholeThin (s : FullEvidence u b k n m) :
    whole u b k n m true d s ≤ whole u b k n m false d s := by
  unfold whole units
  split
  · apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro j _
    unfold rawNum
    split_ifs <;> simp_all
  exact le_rfl

theorem indexBound (s : FullEvidence u b k n m) :
    indexOf u b k n m s < populationSize k n + 1 := by
  have y := shortDegree (factoryGroup k n) u b (stencil b s.1) m s.2
  rw [(counts k n).1] at y
  exact y

theorem packedWhole (R : ℕ) : natCode u b k n m v d R =
    pack R (whole u b k n m v d) (indexOf u b k n m) :=
  Nat.cast_injective (R:=ℚ) ((natEq _ _ _ _ _ _ _ _).trans (powerPanel ..))

theorem recoverWhole (s : ℕ) (h : s < populationSize k n + 1) :
    unitCoeff u b k n m v d s =
      atDegree (whole u b k n m v d) (indexOf u b k n m) s := by
  simp only [unitCoeff,packedWhole]
  apply recover _ _ _ _ (indexBound _ _ _ _ _) _ _ h
  simp [pack]

theorem thinSmaller (s : ℕ) (h : s < populationSize k n + 1) :
    unitCoeff u b k n m true d s ≤ unitCoeff u b k n m false d s := by
  rw [recoverWhole _ _ _ _ _ _ _ _ h,recoverWhole _ _ _ _ _ _ _ _ h]
  exact sum_le_sum fun i _ => wholeThin u b k n m d i
#print axioms thinSmaller
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
