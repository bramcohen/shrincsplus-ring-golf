import Uniform2754HighSourceOrderedEventOrdSourceHits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem wide_hits (v x m : ℕ) (arrive : Bool) :
    (hits v x (2048*m) arrive).card ≤ m := by
  have he : (hits v x (2048*m) arrive).image (fun i => i/2048) ⊆ range m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp only [hits,mem_filter,mem_range] at hi
    rw [mem_range]
    omega
  have hinj : Set.InjOn (fun i => i/2048) (hits v x (2048*m) arrive : Set ℕ) := by
    intro i hi j hj h
    simp only [hits,mem_coe,mem_filter,mem_range] at hi hj
    have hc := Nat.ModEq.add_left_cancel' (x*(2048*m)) (hi.2.trans hj.2.symm)
    unfold Nat.ModEq at hc
    change i/2048 = j/2048 at h
    omega
  exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card he).trans_eq (card_range _))

theorem wide_payment (v x k : ℕ) (hk : 11 ≤ k) (arrive : Bool) :
    ((hits v x (2^k) arrive).card : ℚ) / 2^(k+arrive.toNat) ≤
      1 / 2^(11+arrive.toNat) := by
  have he : 2^k = 2048 * 2^(k-11) := by
    rw [show (2048:ℕ) = 2^11 by decide,←pow_add,Nat.add_sub_of_le hk]
  have hn : (hits v x (2^k) arrive).card ≤ 2^(k-11) := by
    rw [he]
    exact wide_hits _ _ _ _
  have hq : ((hits v x (2^k) arrive).card : ℚ) ≤ 2^(k-11) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right hq (by positivity : (0:ℚ) ≤ 2^(11+arrive.toNat))).trans
  rw [←pow_add,show k-11+(11+arrive.toNat) = k+arrive.toNat by omega]

#print axioms wide_payment
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
