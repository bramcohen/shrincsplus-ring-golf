import Uniform2754IncompleteD1ProbePay
import Uniform2754IncompleteD1MaskBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def pullPrice (r : Row) (t i : ℕ) (ms : List Marks) :=
  (ms.map fun m => probePrice r t i m.sort).sum

theorem pullPriceEq {r : Row} {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) (y : State) (ms : List Marks)
    (fit : ∀ m ∈ ms, m.sort.active.length ≤ (y.reset r t).center) :
    (ms.map fun m => step rankPrice r t f (masked y m.sort)).sum =
      ∑ i ∈ range 5, (pullPrice r t i ms : ℚ) * probePay r t f (y.reset r t) i := by
  unfold pullPrice
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib]
    rw [probeStep cl f y _ (fit m List.mem_cons_self),
      ih (fun z hz => fit z (List.mem_cons_of_mem _ hz))]

def routeProbe (r : Row) (t k h : ℕ) (test : Check) (m : Marks) (i : ℕ) :=
  pullPrice r (t+1) i (maskRoutes (t%4) (min k 4) h test m)

theorem routeProbeEq {r : Row} {t : ℕ} (op : closing r t = false)
    (cl : closing r (t+1) = true) (f : State → ℚ) (s : State) (h : ℕ) (v : Move) (m : Marks)
    (fit : ∀ z ∈ maskRoutes (t%4) (min s.center 4) h v.check m,
      z.sort.active.length ≤ (target r t s {} v |>.reset r (t+1)).center) :
    routedPay rankPrice r t (step rankPrice r (t+1) f) s h v m =
      ∑ i ∈ range 5, (routeProbe r t s.center h v.check m i : ℚ) *
        probePay r (t+1) f ((target r t s {} v).reset r (t+1)) i := by
  unfold routedPay maskPay
  simp only [op,Bool.false_eq_true,if_false]
  exact pullPriceEq cl f _ _ fit

#print axioms routeProbeEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
