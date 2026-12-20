import Uniform2754HighSourceOrderedEventOrdNegativeLaw

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) {H : Ticket → Prop}

theorem wide_floor {t : ℕ} (ht : 1024 < Event.width k * 2^t) :
    rateWide k t ≤ 1/2048 := by
  have e : Event.width k * 2^t = 2^(4+k.val+t) := by
    rw [pow_add,pow_add]
    rfl
  rw [e] at ht
  have hi : 11 ≤ 4+k.val+t := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4+k.val+t ≤ 10)
    omega
  unfold rateWide
  rw [e]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact rateAfter_floor hi

theorem fresh_flat (hr : ranksOnly H) {t : ℕ} (ht : t ≤ 46)
    (h : 1024 < Event.width k * 2^t) : SiteLaw k H t (1/2048) := by
  intro S
  apply (fresh_law k H hr ht S).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (wide_floor k h) (Nat.cast_nonneg _)) (probNN _)

theorem owner_cost (hr : ranksOnly H) (s : Site) :
    probability (fun y => H y ∧ (Event.path k y).site 0 = s) ≤
      probability H * (1/16) := by
  have h := fresh_law k H hr (by decide : 0 ≤ 46) {s}
  simp only [mem_singleton,card_singleton,Nat.cast_one,one_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  fin_cases k <;> decide +kernel

#print axioms owner_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
