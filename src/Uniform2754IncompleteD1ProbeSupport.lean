import Uniform2754IncompleteD1ProbePay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem probePayZero (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (i : ℕ)
    (hi : 2 ≤ i) (off : i ≠ s.center+1 ∨ s.center = 0 ∨ 3 < s.center) :
    probePay r t f s i = 0 := by
  have zero (v : Move) : probeIndex s.center v.check ≠ i := by
    cases c : v.check <;> simp only [probeIndex] <;> first | omega | (split <;> omega)
  unfold probePay binomial
  apply sum_eq_zero
  intro j _
  dsimp only
  split
  · exact mul_zero _
  rw [byProbe]
  generalize uniformMoves r t s j = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,if_neg (zero v),zero_add]
    exact ih

theorem probeShort {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (source : State) (m : Marks)
    (fit : m.active.length ≤ (source.reset r t).center)
    (large : 3 < (source.reset r t).center) :
    step rankPrice r t f (masked source m) =
      ∑ i ∈ range 2, (probePrice r t i m : ℚ) * probePay r t f (source.reset r t) i := by
  rw [probeStep cl f source m fit]
  symm
  apply sum_subset (range_mono (by decide))
  intro i _ off
  rw [probePayZero _ _ _ _ _ (by have := mt mem_range.mpr off; omega)
    (Or.inr (Or.inr large)),mul_zero]

#print axioms probeShort
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
