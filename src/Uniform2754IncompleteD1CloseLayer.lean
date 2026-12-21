import Uniform2754IncompleteD1CloseRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit guard)
set_option Elab.async false

def closeResult (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (ms : ℕ → Marks)
    (n w x j : ℕ) :=
  if t == r.last && j != s.center then 0 else
    ((uniformMoves r t s j).map fun v =>
      (closeRow r t s ms n w x v : ℚ) * closePay r t f s v).sum

theorem closeLayer {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (source : State) (ms : ℕ → Marks)
    {n w b x limit : ℕ} (hw : 0 < w) (hb : b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w n b x = true)
    (pos : 0 < n) (cap : n*n*(2^b * limit) < 2^w)
    (size : ∀ i < n, (ms i).active.length ≤ (source.reset r t).center)
    (bound : let s := source.reset r t
             ∀ j ≤ s.center, ∀ v ∈ uniformMoves r t s j, ∀ i < n,
               moveRate r t s v (ms i) ≤ limit) :
    let s := source.reset r t
    (∑ i ∈ range n, (digit w i x : ℚ) * step rankPrice r t f (masked source (ms i))) =
      binomial s.center (closeResult r t f s ms n w x) := by
  let s := source.reset r t
  have eq (i : ℕ) (hi : i ∈ range n) :
      (digit w i x : ℚ) * step rankPrice r t f (masked source (ms i)) =
        ∑ j ∈ range (s.center+1), (s.center.choose j : ℚ) *
          ((digit w i x : ℚ) * closingValue r t f (masked s (ms i)) j) := by
    rw [closeStep cl _ (masked s (ms i)) _ (maskedReset _ _ _ _) (size i (mem_range.mp hi)),
      binomial,mul_sum]
    apply sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [←mul_sum,closeRowSum cl f s j ms hw hb src pos cap
    (bound j (Nat.le_of_lt_succ (mem_range.mp hj)))]
  rfl

#print axioms closeLayer
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
