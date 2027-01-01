import Uniform2752ReaderWordLaw

/-! To prove uniformity inside a group, move samples between its fibres.
The map only needs to be injective on the source fibre. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {W V : Type} [Fintype V] [DecidableEq V]

theorem UniformOn.of_moves (s : Finset W) (obs : W → V)
    (move : V → V → W → W)
    (stays : ∀ x y w, w ∈ s → obs w = x → move x y w ∈ s ∧ obs (move x y w) = y)
    (undo : ∀ x y w, w ∈ s → obs w = x → move y x (move x y w) = w) :
    UniformOn s obs := by
  intro x
  let f := fun y => s.filter (fun w => obs w = y)
  have le (y : V) : (f x).card ≤ (f y).card := by
    refine card_le_card_of_injOn (move x y) ?_ ?_
    · intro w hw
      exact mem_filter.mpr (stays x y w (mem_filter.mp hw).1 (mem_filter.mp hw).2)
    · intro u hu v hv eq
      rw [← undo x y u (mem_filter.mp hu).1 (mem_filter.mp hu).2, eq,
        undo x y v (mem_filter.mp hv).1 (mem_filter.mp hv).2]
  have total : s.card = ∑ y, (f y).card :=
    card_eq_sum_card_fiberwise (s := s) (t := univ) (f := obs) (fun w _ => mem_univ _)
  have size := sum_le_sum (s := univ) (fun y _ => le y)
  rw [← total, sum_const, card_univ, smul_eq_mul, mul_comm] at size
  have pos : 0 < (Fintype.card V : ℚ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ pos]
  exact_mod_cast size

end
end Uniform2754.Compiler.Tape.ReaderService.Account
