import Uniform2754CarrierRankWitness

/-! The checked rank table bounds the sum of all distinct rank fees in
each fiber. The fresh factorial is the entire rank-side normalization. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.Transition (StatePrice)
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors PhysicalRanks Rolling CarrierSupply CarrierAccept
variable {n g q f : ℕ} {j : Fin 11} {M : Policies} {z : Lanes n} {p : Census}
  {σ : CarrierAccept.Shape} {m : Mask}
set_option maxHeartbeats 2200000

theorem rank_sum {W : StatePrice} (check : Visits.Checked (some j) σ.1 σ.2.1 W)
    (nn : 0 ≤ W σ.2.2.1 m.toFinset) :
    (∑ a ∈ rankKeys g q f j M z p σ m, rankFee σ a) ≤
      W σ.2.2.1 m.toFinset / (σ.2.1.factorial : ℚ) := by
  unfold rankFee
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let S := rankKeys g q f j M z p σ m
  rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · rw [show rankKeys g q f j M z p σ m = ∅ from e,sum_empty]
    exact nn
  let K := find z .centered
  obtain ⟨ck,hi,⟨B,cb,dis⟩,_⟩ := rank_witness ha
  have count : (K ∪ B).card - K.card = σ.2.1 := by
    rw [card_union_of_disjoint dis,Nat.add_sub_cancel_left,cb]
  have h : K ⊆ K ∪ B := subset_union_left
  have eq := Visits.runPrice_sum j h σ.2.2.1 m.toFinset
  rw [count,show K.card = σ.1 from ck,Visits.rankEntry check hi] at eq
  rw [← eq]
  exact _root_.Uniform2754.CarrierRankImage.subsum S (incomingRuns (K ∪ B) K)
    runs (runWords K B) (fun a => a.2.2) _ (runs_inj m)
    (fun r _ => Visits.runPrice_nn _ _ _ _ r)
    (fun _ hx => (rank_witness hx).2.2.2 B cb dis)

#print axioms rank_sum
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
