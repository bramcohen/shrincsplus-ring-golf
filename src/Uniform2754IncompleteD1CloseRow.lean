import Uniform2754IncompleteD1MaskClose
import Uniform2754IncompleteD1RateDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit guard)
open _root_.Uniform2754.D1.Fresh (rateDot sparseRates sparseRateDotEq)
set_option Elab.async false

def closeRow (r : Row) (t : ℕ) (s : State) (ms : ℕ → Marks) (n w x : ℕ) (v : Move) :=
  rateDot w n x (sparseRates w n x (fun i => moveRate r t s v (ms i)))

def closePay (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (v : Move) :=
  (v.weight : ℚ) / 2^v.shift / unit * f (target r t s {} v)

theorem closeRowSum {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (s : State) (j : ℕ) (ms : ℕ → Marks)
    {n w b x limit : ℕ} (hw : 0 < w) (hb : b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w n b x = true)
    (pos : 0 < n) (cap : n*n*(2^b * limit) < 2^w)
    (bound : ∀ v ∈ uniformMoves r t s j, ∀ i < n, moveRate r t s v (ms i) ≤ limit) :
    (∑ i ∈ range n, (digit w i x : ℚ) * closingValue r t f (masked s (ms i)) j) =
      if t == r.last && j != s.center then 0 else
        ((uniformMoves r t s j).map fun v =>
          (closeRow r t s ms n w x v : ℚ) * closePay r t f s v).sum := by
  simp only [closeUniform cl]
  split
  · simp
  generalize uniformMoves r t s j = vs at bound ⊢
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [ih (fun u hu => bound u (List.mem_cons_of_mem _ hu))]
    apply congrArg (· + _)
    rw [closeRow,sparseRateDotEq _ hw hb src pos cap (bound v (by simp)),Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul,mul_assoc]
    rfl

#print axioms closeRowSum
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
