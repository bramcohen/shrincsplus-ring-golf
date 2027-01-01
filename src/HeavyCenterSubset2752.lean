import HeavyCenterFull2752
import HeavyPhysicalJoint2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem center_initial (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (z : Key) :
    2^256 * mass k hn hj z ≤
      value (centerFuture (rowFor k n j) z 0) (initial (rowFor k n j)) := by
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℚ) < 2^256)]
  refine (center_trace k hn hj z).trans ?_
  refine le_trans (box_root k (fun x y => ∑ tr : Trace n j, centerTariff k z tr x y)
    j (centerFuture (rowFor k n j) z 0) ?_)
    (root_bound _ (Event.limits k).1 _ (centerBack_nn _ _ _))
  intro o S
  have bound := center_frame hj lo z (Nat.zero_le _) (Frame.first k o S)
    (initial_coherent k (centerTariff k z) o S)
  rw [Frame.first_node] at bound
  simpa only [Node.charge,rootNode,Frame.allowance,Frame.first,one_mul] using bound

theorem value_sum {I : Type} (A : Finset I) (f : I → State → ℚ) (l : Layer) :
    value (fun s => ∑ i ∈ A, f i s) l = ∑ i ∈ A, value (f i) l := by
  induction l with
  | nil => simp [value]
  | cons v l ih => simp only [value_cons,ih,mul_sum,sum_add_distrib]

theorem step_sum {I : Type} (A : Finset I) (f : I → State → ℚ) (r : Row) (t : ℕ) (s : State) :
    step rankPrice r t (fun u => ∑ i ∈ A, f i u) s =
      ∑ i ∈ A, step rankPrice r t (f i) s := by
  unfold step
  induction expand r t s with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
    simp only [stepValue,mul_sum]

def onSet (r : Row) (A : Finset (Cell n)) (t : ℕ) (s : State) :=
  ∑ z ∈ A, centerFuture r z.val t s

theorem set_initial (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (A : Finset (Cell n)) :
    (∑ z ∈ A, 2^256 * mass k hn hj z.val) ≤
      value (onSet (rowFor k n j) A 0) (initial (rowFor k n j)) := by
  unfold onSet
  rw [value_sum A (fun z => centerFuture (rowFor k n j) z.val 0)]
  exact sum_le_sum fun z _ => center_initial k hn hj lo z.val

theorem set_nn (r : Row) (A : Finset (Cell n)) (t : ℕ) (s : State) :
    0 ≤ onSet r A t s := sum_nonneg fun _ _ => centerBack_nn _ _ _ _

theorem set_step (r : Row) (A : Finset (Cell n)) {t : ℕ} (ht : t ≤ r.last) :
    onSet r A t = step rankPrice r t (onSet r A (t+1)) := by
  funext s
  unfold onSet
  rw [step_sum A (fun z => centerFuture r z.val (t+1))]
  exact sum_congr rfl fun z _ => congrFun (centerFuture_step r z.val ht) s

#print axioms center_initial
#print axioms value_sum
#print axioms step_sum
#print axioms set_initial
#print axioms set_nn
#print axioms set_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
