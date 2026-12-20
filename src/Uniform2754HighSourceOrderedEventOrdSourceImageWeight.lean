import Uniform2754HighSourceOrderedEventOrdSourceChance
import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


namespace Packed.Markers.Source

theorem image_weight (k : Fin 3) {a n : ℕ} (hi : a+n ≤ 46)
    (H : Ticket → Prop) (code : Ticket → ℕ) (f : ℕ → ℚ)
    (stable : ∀ x, H x → ∀ b : Bits n, H (Wide.replace x a b))
    (mem : ∀ x, H x → code x < 2^n)
    (inj : ∀ x y, H x → H y → code x = code y →
      read (Event.path k x) a n = read (Event.path k y) a n)
    (hf : ∀ i, 0 ≤ f i) :
    VisitBound.weight H (fun x => f (code x)) ≤
      probability H * ((∑ i ∈ range (2^n), f i) / 2^n) := by
  have he : VisitBound.weight H (fun x => f (code x)) =
      ∑ i ∈ range (2^n), probability (fun x => H x ∧ code x = i) * f i := by
    unfold VisitBound.weight probability avg
    simp only [div_mul_eq_mul_div,sum_mul]
    rw [←sum_div]
    conv_rhs => rw [sum_comm]
    apply congrArg (fun u : ℚ => u / (Fintype.card Ticket : ℚ))
    apply sum_congr rfl
    intro x _
    by_cases h : H x
    · simp [Masks.ind,h,mem x h,ite_mul]
    simp [Masks.ind,h]
  rw [he,Finset.sum_div,mul_sum]
  apply sum_le_sum
  intro i _
  have h := image_bound k hi H (fun x => code x = i) {i} code stable
    (fun _ _ hx => mem_singleton.mpr hx) (fun x y hx _ hy _ => inj x y hx hy)
  apply (mul_le_mul_of_nonneg_right h (hf i)).trans
  rw [card_singleton,Nat.cast_one]
  exact le_of_eq (by ring)

#print axioms image_weight
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
