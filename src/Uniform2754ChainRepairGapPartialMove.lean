import Uniform2754ChainRepairGapPartialBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n c u : ℕ} {b : Fin 11} {f : Bits 4} {g : Fin n → Status}
    {m : Mask} {l : Labeling m (Fin n)}

theorem viaBand (c : ℕ) (V : ℕ → ℚ) (x : Choices g u b.val f (role l)) :
    maskFee b c u g (picked x) * V (activeChoices (picked x)).card =
      ∑ p : Pick (Fin n), (weight g u b.val p / discount m) * V (countBand g p) *
        ∏ j, shortRaw b.val c (g j) (p j) (picked x j) := by
  have eq (p : Pick (Fin n)) :
      weight g u b.val p / discount m * V (countBand g p) *
        (∏ j,shortRaw b.val c (g j) (p j) (picked x j)) =
      (if p=pickBand g (picked x) then maskFee b c u g (picked x) * V (countBand g p) else 0) := by
    have pos : discount m ≠ 0 := by unfold discount;split <;> norm_num
    rw [mul_right_comm,div_mul_eq_mul_div,separate]
    split <;> simp [pos]
  simp_rw [eq]
  rw [activeBand,sum_ite_eq',if_pos (mem_univ _)]

theorem bandCount {p : Pick (Fin n)} (h : weight g u b.val p ≠ 0)
    (r : Restrict b.val g) :
    countBand g p = (atAge b.val g 0).card + load p false + load p true := by
  let S := atAge b.val g 0
  have eq (j) : j∈S ↔ (g j).live=true := by simp [S,atAge,(legalAge (r.1 j)).1]
  have dis : ∀ j∈S, p j=none := fun j hj => validOff h j ((eq j).mp hj)
  let A := univ.filter fun j => p j=some false
  let B := univ.filter fun j => p j=some true
  have ab : Disjoint S A := disjoint_left.mpr fun j m t =>
    (by have := (mem_filter.mp t).2; rw [dis j m] at this;contradiction)
  have cd : Disjoint (S ∪ A) B := by
    refine disjoint_left.mpr fun j m t => ?_
    have k := (mem_filter.mp t).2
    rcases mem_union.mp m with l|l
    · rw [dis j l] at k; contradiction
    have := (mem_filter.mp l).2
    rw [k] at this; contradiction
  have e : univ.filter (fun j => (g j).live=true ∨ p j≠none) = S∪A∪B := by
    ext j
    simp only [mem_union,eq,A,B,mem_filter,mem_univ,true_and]
    cases p j with
    | none => simp
    | some a => cases a <;> simp
  rw [countBand,e,card_union_of_disjoint cd,card_union_of_disjoint ab]
  rfl
#print axioms bandCount
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
