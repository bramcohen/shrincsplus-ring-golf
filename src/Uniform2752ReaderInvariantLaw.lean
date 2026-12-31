import Uniform2752ReaderMiddleLaw

/-! Derive the required probe histogram from a record that is unchanged
by any one allowed label replacement. Empty groups need no normalization. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Uniform2754.Menu Uniform2754.Menu.Transport
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000

variable {W D B : Type} [Fintype D] [DecidableEq D] [Fintype B]

theorem MiddleLaw.of_invariant (s : Finset W) (event : W → Prop)
    (E : D → Finset Label) (small : ∀ i, (E i).card ≤ 24)
    (q : Probe.Query D) (blind : Probe.Blind E q)
    (obs : W → D → Label) (into : ∀ w ∈ s, obs w ∈ box E)
    (p : (D → Label) → B → Prop) (wt : B → ℚ) (fixed : Invariant E p)
    (counts : ∀ x ∈ box E, ((s.filter (fun w => obs w = x)).card : ℚ) =
      prior x * rest p wt x)
    (cover : ∀ w ∈ s, event w → Probe.hit q (obs w)) : MiddleLaw s event := by
  refine ⟨D, inferInstance, inferInstance, E, q, obs, small, blind, into, ?_, cover⟩
  intro x hx
  by_cases h : s = ∅
  · simp [h]
  have total : (s.card : ℚ) = ∑ y ∈ box E, prior y * rest p wt y := by
    rw [card_eq_sum_card_fiberwise (s := s) (t := box E) (f := obs) into, Nat.cast_sum]
    exact sum_congr rfl counts
  have pos : 0 < (s.card : ℚ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  have e := joint E fixed wt hx (total ▸ pos)
  rw [← total, ← counts x hx] at e
  exact le_of_eq ((div_eq_iff pos.ne').mp e |>.trans (mul_comm _ _))

end
end Uniform2754.Compiler.Tape.ReaderService.Account
