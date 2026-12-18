import Uniform2754OutsideTripleEdgeTrafficBill
import Uniform2754OutsideTripleWindowPins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor Repair Interior Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
variable {n j : ℕ} {T : List ℕ} {D : Traffic n}

theorem orders (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket) (v : Names n) :
    (∑ a, D.weight k r a * booked k j r v a) ≤
      amount k r D (pin k j r v) * ∑ a : Bucket n, taken k r a := by
  refine le_trans ?_ (trafficBill h hj k r (pinBound k r v hj))
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ((D.supported k r).nn a)
  unfold booked Masks.ind
  split
  next e => rw [if_pos (And.intro (fun i => assignedSeen (e.1 i)) e.2)]
  next => split <;> norm_num

theorem restBill (h : D.Tight j T) (hj : j≤27) (k : Fin 3) (r : Ticket) :
    (∑ a, D.weight k r a * taken k r a) ≤
      amount k r D (fun _ => []) * ∑ a : Bucket n, taken k r a := by
  have u (i : Fin n) : appendable j [] := fun _ e t => ⟨e,by simpa using t.trans (by omega : j ≤ 33)⟩
  simpa [taken,seen] using trafficBill (E:=fun _ => []) h hj k r u

#print axioms orders
#print axioms restBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
