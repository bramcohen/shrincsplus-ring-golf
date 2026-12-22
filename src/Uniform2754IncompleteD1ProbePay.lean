import Uniform2754IncompleteD1ProbeRow
import Uniform2754IncompleteD1CloseRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def byProbe (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (vs : List Move) (i : ℕ) :=
  (vs.map fun v => if probeIndex s.center v.check = i then closePay r t f s v else 0).sum

theorem byProbeEq (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (m : Marks)
    (fit : m.active.length ≤ s.center) (vs : List Move) :
    (vs.map fun v => (moveRate r t s v m : ℚ) * closePay r t f s v).sum =
      ∑ i ∈ range 5, (probePrice r t i m : ℚ) * byProbe r t f s vs i := by
  unfold byProbe
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [ih,moveProbe r t s v m fit]
    simp only [mul_ite,mul_zero,sum_ite_eq,mem_range,probeBound,if_true]

def probePay (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (i : ℕ) :=
  binomial s.center (fun j => if t == r.last && j != s.center then 0 else
    byProbe r t f s (uniformMoves r t s j) i)

theorem probeStep {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (source : State) (m : Marks)
    (fit : m.active.length ≤ (source.reset r t).center) :
    step rankPrice r t f (masked source m) =
      ∑ i ∈ range 5, (probePrice r t i m : ℚ) * probePay r t f (source.reset r t) i := by
  let s := source.reset r t
  rw [closeStep cl _ (masked s m) _ (maskedReset _ _ _ _) fit]
  simp only [probePay,binomial,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [closeUniform cl]
  split
  · simp
  rw [←show s = source.reset r t from rfl]
  have eq := byProbeEq r t f s m fit (uniformMoves r t s j)
  unfold closePay at eq
  rw [eq,mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

#print axioms probeStep
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
