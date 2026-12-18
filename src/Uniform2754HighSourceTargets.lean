import Uniform2754HighSourceConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) {n : ℕ}
def reaches (C : Finset (ℕ × Site)) (x : Ticket) :=
  ∃ c ∈ C, (Event.path k x).site (c.1+11) = c.2

theorem reachCost (C : Finset (ℕ × Site)) (H : Ticket → Prop)
    (valid : ∀ c ∈ C, c.1+11 ≤ 44)
    (stable : ∀ c ∈ C, ∀ x b, H x → H (rewriteBits k c.1 x b)) :
    probability (fun x => H x ∧ reaches k C x) ≤ probability H * (C.card/2048) := by
  let f := fun (c : ℕ × Site) x => H x ∧ (Event.path k x).site (c.1+11) = c.2
  have one (c : ℕ × Site) (hc : c ∈ C) : probability (f c) ≤ probability H / 2048 :=
    prefixPoint k (valid c hc) c.2 H (stable c hc)
  have total := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at total
  refine le_trans ?_ (total.trans (le_of_eq (by ring)))
  unfold probability avg
  rw [←sum_div,sum_comm (s:=C)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have nn (c : ℕ × Site) (_ : c ∈ C) : 0 ≤ Masks.ind (f c x) := by
    unfold Masks.ind
    split <;> norm_num
  by_cases h : H x ∧ reaches k C x
  · obtain ⟨c,hc,e⟩ := h.2
    have u : f c x := ⟨h.1,e⟩
    simpa only [Masks.ind,if_pos h,if_pos u] using single_le_sum nn hc
  rw [show Masks.ind (H x ∧ reaches k C x)=0 from if_neg h]
  exact sum_nonneg nn

theorem targetsTail (s : Finset (Fin n)) (H : Fin n → Ticket → Prop)
    (C : Fin n → Finset (ℕ × Site)) (d late : ℕ) (E : ℚ)
    (valid : ∀ i ∈ s, ∀ c ∈ C i, c.1+11 ≤ 44)
    (stable : ∀ i ∈ s, ∀ c ∈ C i, ∀ x b, H i x → H i (rewriteBits k c.1 x b))
    (mass : ∑ i ∈ s, ((C i).card:ℚ)/2048 ≤ 16*(2*E+late/2048)) :
    probability (fun a => history H a ∧ d≤(liveSet s (fun i => reaches k (C i)) a).card) ≤
      probability (history H) * min 1 ((16*(2*E+late/2048))^d / d.factorial) := by
  apply historyTail s H _ (fun i => ((C i).card:ℚ)/2048) (fun _ => by positivity) d late E mass
  intro i hi
  exact reachCost k (C i) (H i) (valid i hi) (stable i hi)

theorem rewriteEarlier {a t : ℕ} (h : t≤a) (hi : t≤44) (x : Ticket) (b : Bits 11) :
    (Event.path k (rewriteBits k a x b)).site t = (Event.path k x).site t := by
  rw [←drawSite k _ _ hi,←drawSite k x _ hi,rewriteBits,Equiv.apply_symm_apply]
  exact patchStart k a _ b t h

theorem earlierStable (A : Finset (ℕ × Site)) (a : ℕ) (ha : a ≤ 44)
    (prior : ∀ c ∈ A, c.1+11 ≤ a) (x : Ticket) (b : Bits 11) :
    reaches k A (rewriteBits k a x b) ↔ reaches k A x := by
  unfold reaches
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  rw [rewriteEarlier k (prior c hc) ((prior c hc).trans ha)]
#print axioms targetsTail
#print axioms earlierStable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
