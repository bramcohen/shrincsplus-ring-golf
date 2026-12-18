import Uniform2754ChainGuardFinish
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

set_option exponentiation.threshold 1000
open ChainGuard Saturate

theorem cellCap (k i : ℕ) (hi : i ≤ 4) : cell k i false ≤ 1 := by
  rw [simpleEq,reduced k i false hi,div_le_one (show 0 < (denom:ℚ) by unfold denom;positivity)]
  suffices e : cellNum k i false ≤ denom by exact_mod_cast e
  by_cases h : 4 ≤ k
  · exact le_of_eq (if_pos h)
  interval_cases k <;> interval_cases i <;> decide

theorem runCap (k : ℕ) (L : List ℕ) (hl : ∀ x ∈ L, x ≤ 2048) (i : ℕ) :
    run (fun r => cell k r false) (L.map prob) i ≤ 1 := by
  induction L generalizing i with
  | nil => exact cellCap k _ (min_le_left _ _)
  | cons x L ih =>
    have hx := hl x (by simp)
    have h : prob x ≤ 1 := by
      rw [prob,div_le_one (by norm_num : (0:ℚ)<2048)]
      exact_mod_cast hx
    have h' : 0 ≤ prob x := by unfold prob;positivity
    have tl := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,run]
    exact (add_le_add (mul_le_mul_of_nonneg_left (tl i) (sub_nonneg.mpr h))
      (mul_le_mul_of_nonneg_left (tl _) h')).trans (by ring_nf; exact le_rfl)

theorem numCap (k l w h : ℕ) : ChainGuard.numerator k l w h false ≤ denom*2048^(l+(w+h)) := by
  have hl : ∀ x ∈ ChainGuard.schedule l w h, x ≤ 2048 := by
    intro x hx
    simp [ChainGuard.schedule,List.mem_replicate] at hx
    omega
  have a := runCap k (ChainGuard.schedule l w h) hl 0
  rw [runEq,ChainGuard.value,div_le_one (by unfold denom; positivity)] at a
  exact_mod_cast a

theorem roundCap {a b : ℕ} (le : a ≤ b) (hb : 0 < b) : roundUp a b ≤ U := by
  rw [roundUp,ceilDiv,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, Nat.mul_comm U b]
  have := Nat.mul_le_mul_right U le
  omega

theorem dyadicCap (q k l w h i : ℕ) : dyadic q k l w h i ≤ U := by
  have hd : 0 < denom := by decide
  have d : 0 < denom*2048^(l+(w+h)) := by positivity
  have a := numCap k l w h
  unfold dyadic
  dsimp only
  split
  · exact roundCap a d
  rename_i hc
  have hd' := Nat.mul_pos d (denPos (not_or.mp hc).2 i)
  have hle := Nat.mul_le_mul_right (laneDen k i) a
  unfold roundClip
  split
  · exact roundCap (by omega) hd'
  refine roundCap (Nat.mul_le_mul hle (Nat.sub_le ..)) (Nat.mul_pos hd' ?_)
  omega

omit [DecidableEq H] in
theorem roundedCap (s : H → Kind) (i : ℕ) : roundedRow s i < 2^293 :=
  lt_of_le_of_lt (dyadicCap ..) (by decide)
#print axioms roundedCap
end
end Uniform2754.ChainDetailed
