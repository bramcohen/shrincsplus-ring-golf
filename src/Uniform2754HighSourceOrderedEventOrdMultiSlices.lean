import Uniform2754HighSourceOrderedEventOrdMultiPayout
import Uniform2754HighSourceOrderedEventOrdMultiFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ) (p : Fin 4)

def frontGroup (l : List Outcome) : ℚ :=
  if collected paid l p then 0 else groupPay paid fee tail n l

theorem group_slices (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    slices none (groupPay paid fee tail n) := by
  intro l r
  simp only [group_slice,admissible]
  exact joint_increasing _ fee tail _ hf hn hm

theorem front_slices (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    slices (some p) (frontGroup paid fee tail n p) := by
  intro l r
  by_cases hp : collected paid (l ++ r) p = true
  · simp only [frontGroup,collected_cons,hp,Bool.true_or,ite_true,admissible]
    exact ⟨fun _ _ => le_rfl,fun _ _ _ _ => le_rfl,fun _ => le_rfl⟩
  have he : collected paid (l ++ r) p = false := Bool.eq_false_iff.mpr hp
  simp only [frontGroup,collected_cons,he,Bool.false_or,group_slice,admissible]
  exact joint_front p _ fee tail _ hf hn hm

#print axioms front_slices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
