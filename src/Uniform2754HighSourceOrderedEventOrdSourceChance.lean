import Uniform2754HighSourceOrderedEventOrdSourceInject

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


namespace Packed.Markers.Source

theorem image_bound (k : Fin 3) {a n : ℕ} (hi : a+n ≤ 46)
    (H P : Ticket → Prop) (S : Finset ℕ) (code : Ticket → ℕ)
    (stable : ∀ x, H x → ∀ b : Bits n, H (Wide.replace x a b))
    (mem : ∀ x, H x → P x → code x ∈ S)
    (inj : ∀ x y, H x → P x → H y → P y → code x = code y →
      read (Event.path k x) a n = read (Event.path k y) a n) :
    probability (fun x => H x ∧ P x) ≤ probability H * ((S.card:ℚ)/2^n) := by
  have h := image_count k hi H P S code stable mem inj
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have count {X : Type} [Fintype X] (Q : X → Prop) [DecidablePred Q] :
      probability Q = ((univ.filter Q).card : ℚ) / Fintype.card X := by
    have he : (∑ x : X, Masks.ind (Q x)) = ∑ _x ∈ univ.filter Q, (1:ℚ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hq : Q x <;> simp [Masks.ind,hq]
    unfold probability avg
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      congrArg (fun v : ℚ => v / Fintype.card X) he
  rw [count,count]
  simp only [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have lift (a b c : ℕ) (hle : a * 2^n ≤ b*c) :
      (a : ℚ) * 2^n ≤ (b : ℚ) * c := by exact_mod_cast hle
  exact lift (univ.filter (fun x => H x ∧ P x)).card (univ.filter H).card S.card h

#print axioms image_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
