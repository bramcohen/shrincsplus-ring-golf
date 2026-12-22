import Uniform2754IncompleteD1MaskLookup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit guard)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

def routedPay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h : ℕ) (v : Move) (m : Marks) :=
  ((maskRoutes (t%4) (min s.center 4) h v.check m).map
    (maskPay p r t f (target r t s {} v))).sum

theorem maskBatch (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h j n : ℕ) (ms : ℕ → Marks) (mass : ℕ → ℕ) (out : Move → ℚ)
    (row : ∀ v ∈ uniformMoves r t s (j+h), v.weight ≠ 0 →
      (∑ i ∈ range n, (mass i : ℚ) * routedPay p r t f s h v (ms i)) = out v) :
    (∑ i ∈ range n, (mass i : ℚ) * maskModes p r t f s (ms i) h j) =
      if t == r.last && j+h != s.center then 0 else
        ((uniformMoves r t s (j+h)).map fun v => (v.weight : ℚ) / 2^v.shift * out v).sum := by
  unfold maskModes
  split
  · simp
  generalize uniformMoves r t s (j+h) = movesList at row ⊢
  induction movesList with
  | nil => simp
  | cons v vs ih =>
    have tail := ih (fun u hu => row u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [tail]
    apply congrArg (· + _)
    by_cases zero : v.weight = 0
    · simp [zero]
    rw [←row v (by simp) zero,mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

#print axioms maskBatch
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
