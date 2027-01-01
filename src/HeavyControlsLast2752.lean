import HeavyControlsForty2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}
variable {b y : Bucket n}

def lanes44 (v : Population k n j x) (i : Fin n) : Lane :=
  let a := joinCap j (begins v i)
  if i ∈ v.C then ⟨1,1/(2:ℚ)^(44-(j+1)),0⟩
  else ⟨1+a,a,extraCap j (begins v i)⟩

open Close in
theorem controls44 (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (lo : 40 ≤ j) (hi : j < 44) (m : ℕ) :
    Controls (Census.actualEntry 44 m v) (lanes44 v) := by
  have lift (i : Fin n) : liftRate v i ≤ joinCap j (begins v i) := by
    unfold liftRate
    split
    · next h => exact join_cap gen hit (by omega) hi 44 (by simp [show ¬j < 40 by omega]) i h.1 h.2
    · unfold joinCap
      split <;> norm_num
  have pos (i : Fin n) : 0 < 1 + liftRate v i := add_pos_of_pos_of_nonneg one_pos (liftNN v i)
  refine ⟨fun i => (pos i).le,?_,?_,?_,?_,?_,select_nn v 44 m,?_⟩
  · intro i
    change 0 ≤ if i ∈ v.C then Close.pointRate (j+1) else liftRate v i
    split
    · unfold Close.pointRate
      positivity
    · exact liftNN v i
  · intro i
    apply mul_nonneg (pos i).le
    change 0 ≤ if i ∈ v.C then 0 else (guardUnits (begins v i)/2048)/(1+liftRate v i)
    split
    · exact le_rfl
    · exact div_nonneg (by unfold guardUnits; positivity) (pos i).le
  · intro i
    change 1 + liftRate v i ≤ _
    by_cases c : i ∈ v.C
    · simp [lanes44,c,liftRate]
    · simpa [lanes44,c] using add_le_add (le_refl (1:ℚ)) (lift i)
  · intro i
    change (if i ∈ v.C then Close.pointRate (j+1) else liftRate v i) ≤ _
    by_cases c : i ∈ v.C
    · simp [lanes44,c,Close.pointRate,min_eq_right (by omega : 44-(j+1) ≤ 11)]
    · simpa [lanes44,c] using lift i
  · intro i
    change (1 + liftRate v i) *
      (if i ∈ v.C then 0 else (guardUnits (begins v i)/2048)/(1+liftRate v i)) ≤ _
    by_cases c : i ∈ v.C
    · simp [c,lanes44]
    · rw [if_neg c,mul_div_cancel₀ _ (pos i).ne']
      simpa [c,lanes44] using guard_cap (by omega : 36 ≤ j) hi (begins v i)
  · intro i h
    have hn := (liftNN v i).trans (lift i)
    simpa [lanes44,select_nc 44 m i h] using hn

#print axioms controls44
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
