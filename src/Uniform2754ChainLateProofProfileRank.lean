import Uniform2754ChainLateProofProfileBound
import Mathlib.Data.Fin.Tuple.Sort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem Profile.rank (r : Fin n → ℚ) (a : Fin n) (t : ℚ) (ht : t < r a) :
    ((Tuple.sort fun i => -r i).symm a).val < (univ.filter (fun i => t < r i)).card := by
  let e := Tuple.sort fun i => -r i
  have sub : (Iic (e.symm a)).image e ⊆ univ.filter (fun i => t < r i) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    have le : -r (e c) ≤ -r (e (e.symm a)) :=
      Tuple.monotone_sort (fun i => -r i) (mem_Iic.mp hc)
    rw [Equiv.apply_symm_apply] at le
    exact mem_filter.mpr ⟨mem_univ _,ht.trans_le (neg_le_neg_iff.mp le)⟩
  have m := card_le_card sub
  rw [card_image_of_injective _ e.injective,Fin.card_Iic] at m
  exact m

theorem Profile.ofCounts {p : Profile} {v : Population k n j x}
    (high : (univ.filter (fun a => 4 < v.base a)).card ≤ p.high)
    (mid : (univ.filter (fun a => 2 < v.base a)).card ≤ p.high + p.mid)
    (recent : (univ.filter (fun a => 1 < v.base a)).card ≤ p.recent) :
    p.covers v := by
  refine ⟨(Tuple.sort fun i => -v.base i).symm,fun a => ?_⟩
  unfold Profile.rate
  split
  · unfold Population.base datedRate
    split_ifs
    · norm_num
    · norm_num
    · norm_cast
      apply le_trans (min_le_left _ _)
      unfold baseFee priorFee
      simp only
      split_ifs <;> norm_num
  next h =>
    split
    · exact le_of_not_gt fun gt => h ((rank v.base a 4 gt).trans_le high)
    next m =>
      split
      · exact le_of_not_gt fun gt => m ((rank v.base a 2 gt).trans_le mid)
      next r => exact le_of_not_gt fun gt => r ((rank v.base a 1 gt).trans_le recent)

#print axioms Profile.ofCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
