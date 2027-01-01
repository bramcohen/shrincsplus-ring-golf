import HeavyCenterTerminal2752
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

def centerBack (r : Row) (z : Key) : ℕ → State → ℚ
  | 0 => centerEnd r z
  | u+1 => step rankPrice r (r.last-u) (centerBack r z u)

def centerFuture (r : Row) (z : Key) (t : ℕ) :=
  centerBack r z (r.last+1-t)

theorem centerBack_nn (r : Row) (z : Key) (u : ℕ) : ∀ s, 0 ≤ centerBack r z u s := by
  induction u with
  | zero => exact centerEnd_nn r z
  | succ u ih => exact step_nn _ _ _ _ ih

theorem centerFuture_step (r : Row) (z : Key) {t : ℕ} (le : t ≤ r.last) :
    centerFuture r z t = step rankPrice r t (centerFuture r z (t+1)) := by
  unfold centerFuture
  rw [show r.last+1-t = r.last-t+1 by omega,centerBack,
    show r.last-(r.last-t) = t by omega,Nat.add_sub_add_right]

def centerFull (r : Row) (z : Key) :=
  value (centerEnd r z) (layers rankPrice r (r.last+1))

theorem center_forward (r : Row) (z : Key) :
    value (centerFuture r z 0) (initial r) ≤ centerFull r z := by
  have go (t : ℕ) (le : t ≤ r.last+1) :
      value (centerFuture r z 0) (initial r) ≤ value (centerFuture r z t) (layers rankPrice r t) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [layers,value_collect]
      refine (ih (by omega)).trans (value_edges _ ?_)
      intro v _
      rw [centerFuture_step r z (by omega : t ≤ r.last)]
      exact step_bound rankPrice r t v.1 v.2 _ (centerBack_nn _ _ _)
  have h := go (r.last+1) le_rfl
  rw [show centerFuture r z (r.last+1) = centerEnd r z by
    rw [centerFuture,Nat.sub_self,centerBack]] at h
  exact h

theorem center_root (r : Row) (z : Key) (pos : 0 < r.width) :
    root r (centerFuture r z 0) ≤ centerFull r z / 2^256 :=
  (root_bound r pos _ (centerBack_nn _ _ _)).trans
    (div_le_div_of_nonneg_right (center_forward r z) (by positivity))

#print axioms centerBack_nn
#print axioms centerFuture_step
#print axioms center_forward
#print axioms center_root
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
