import Uniform2752ReaderMarkerBlocks

/-! The second residual inequality on the full population. A service
execution is needed only for usable extensions. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2000

theorem count {U : Type} [Fintype U] (q : U → Prop) [DecidablePred q] :
    (∑ i, ind (q i)) = (Fintype.card {i // q i} : ℚ) := by
  rw [← Fintype.sum_subtype_add_sum_subtype q]
  have full : (∑ i : {i // q i}, ind (q i.val)) = ∑ _i : {i // q i}, (1 : ℚ) :=
    sum_congr rfl fun i _ => ind_one i.property
  have zero : (∑ i : {i // ¬ q i}, ind (q i.val)) = 0 :=
    sum_eq_zero fun i _ => by unfold ind; exact if_neg i.property
  rw [full,zero,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]

namespace Machine

variable {Z S Q A P : Type} [Fintype Z] [Fintype P] {N : ℕ}
    (m : Machine Z S Q A P) {T : P → Type} (proj : ∀ p, Z → T p)
    (deleted : P → Q → Prop) (supports : P → Z → Prop)

theorem marker_total (live : Z → Prop) (d : ∀ z, live z → Slots P N)
    (star mid : Z → ℚ) (ε : ℚ)
    (size : (Fintype.card {z // ¬ live z} : ℚ) = ε * Fintype.card Z)
    (h : m.Transfer proj deleted supports)
    (sim : ∀ z hz, m.Simulates proj deleted supports z (d z hz))
    (stars : ∀ z hz, (∑ i, ind ((d z hz).star i)) ≤ star z)
    (middle : ∀ z hz, (∑ i, ind ((d z hz).mid i ≠ none)) ≤ mid z)
    (nn : ∀ z, ¬ live z → 0 ≤ star z ∧ 0 ≤ mid z) :
    119808 * (∑ z, ∑ p, ind (Witness proj supports p (proj p z))) ≤
      (∑ z, star z) + 119808 * (∑ z, mid z) +
      3115008 * 2^40 * ε * (Fintype.card Z : ℚ) := by
  refine Population.slot_total live _ star mid ε size ?_ ?_
  · intro z hz
    have hs := stars z hz
    have hm := middle z hz
    rw [count] at hs hm ⊢
    exact (m.usable proj deleted supports z (d z hz) h (sim z hz)).trans
      (add_le_add hs (mul_le_mul_of_nonneg_left hm (by decide +kernel)))
  · intro z hz
    refine ⟨?_,nn z hz⟩
    rw [count]
    exact_mod_cast m.cap proj deleted supports h z

end Machine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
