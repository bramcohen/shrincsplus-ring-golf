import Uniform2754ChainRepairPostBill
import Alias29PinFlexTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
namespace Post
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins


def forced (W : H → Bool → ℚ) (g : H → Status) (j : H) (b : Bool) :=
  if b ∨ (g j).live then W j b else 0

theorem exactPay {t : Whole H} (m : full w R g t) :
    pay W (tag8 t)=pay (forced W g) (tag8 t) := by
  unfold pay
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rcases m.2 j with h|h
  · simp only [forced,h,or_true,if_true]
  exact (if_pos (show decide (j∈(tag8 t).1)=true ∨ (g j).live=true from Or.inl (decide_eq_true h))).symm

theorem table {A : Finset (Whole H)} (h : ∀ j b,0 ≤ W j b) (m : ∀ t∈A,full w R g t) :
    ∑ t∈A,pay W (tag8 t) ≤ sumPay (forced W g) g R := by
  have hn : ∀ j b,0≤forced W g j b := fun j b => by unfold forced;split;exact h _ _;exact le_rfl
  refine le_trans (le_of_eq (sum_congr rfl fun t a => exactPay (W:=W) (m t a))) ?_
  refine (compressed hn A (fun t ht => (m t ht).1.2)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,a,rfl⟩ := mem_image.mp hk
    exact tagMem (m t a).1.2
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (payNN hn k)

theorem total (W : H → Bool → ℚ) (g : H → Status) :
    meanPay (forced W g) g =
    ((∏ j∈centers g,W j false) * (∏ j∈others g,W j true)) *
      table8 (centers g).card (others g).card := by
  rw [compute,amount,sum_eq_single (others g)]
  · have e (j) (u : j∈centers g) : forced W g j false=W j false := by
      simp [forced,(mem_filter.mp u).2]
    simp only [weight,prod_congr rfl e,sdiff_self,prod_empty,mul_one]
    simp [forced]
  · intro s m ne
    obtain ⟨j,a,b⟩ := not_subset.mp (show ¬others g ⊆ s from fun h => ne
      (Subset.antisymm (mem_powerset.mp m) h))
    have z : forced W g j false=0 := by simp [forced,(mem_filter.mp a).2]
    unfold weight
    rw [prod_eq_zero (mem_sdiff.mpr ⟨a,b⟩) z,mul_zero,zero_mul]
  exact fun h => (h (mem_powerset.mpr (Subset.refl _))).elim
#print axioms table
#print axioms total
end Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
