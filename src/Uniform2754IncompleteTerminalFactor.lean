import Uniform2754IncompleteTerminalSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {s u v : Finset (Fin n)} {m d : ℕ}

theorem factorNN (m d : ℕ) : 0 ≤ factor m d := by unfold factor; positivity

theorem splitFactor (s u : Finset (Fin n)) (m d : ℕ) :
    ((splits s u m d).card : ℚ) * (factor m d * factor (s.card-m) ((s ∩ u).card-d)) ≤
      factor s.card (s ∩ u).card := by
  by_cases ne : (splits s u m d).Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨inc,sz,marked,plain,_⟩ := splitSizes hv
    have ld : d ≤ (s ∩ u).card := marked ▸ card_le_card (inter_subset_inter inc (Subset.refl _))
    have lm : m-d ≤ (s \ u).card := plain ▸ card_le_card (sdiff_subset_sdiff inc (Subset.refl _))
    have bound : d ≤ m := by rw [←marked,←sz]; exact card_le_card inter_subset_left
    have h := card_sdiff_add_card_inter s u
    have count : ((splits s u m d).card : ℚ) ≤
        ((s ∩ u).card.choose d : ℚ) * (s \ u).card.choose (m-d) := by
      exact_mod_cast splitCount s u m d
    refine le_trans (mul_le_mul_of_nonneg_right count (mul_nonneg (factorNN ..) (factorNN ..))) ?_
    unfold factor
    rw [show s.card-m-((s ∩ u).card-d) = (s \ u).card-(m-d) by omega,
      show s.card-(s ∩ u).card = (s \ u).card by omega]
    exact le_of_eq (by
      rw [←GuardTile.chooseFact ld,←GuardTile.chooseFact lm]
      ring)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_mul]
  exact factorNN _ _

theorem sumSplits (s u : Finset (Fin n)) (m d : ℕ) (F : Finset (Fin n) → ℚ) (A : ℚ)
    (nn : 0 ≤ A)
    (pay : ∀ v ∈ splits s u m d,
      F v ≤ factor m d * factor (s.card-m) ((s ∩ u).card-d) * A) :
    ∑ v ∈ splits s u m d, F v ≤ factor s.card (s ∩ u).card * A := by
  refine (sum_le_sum pay).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (splitFactor ..) nn

#print axioms sumSplits
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
