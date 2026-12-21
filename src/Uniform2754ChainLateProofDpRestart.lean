import Uniform2754ChainLateProofDpMinimum
import Uniform2754ChainLateProofDirectCost

/-! Only restarts can charge the daily product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}

theorem retained_unit {v : Ticket} {t : ℕ} (same : together k x v t) :
    rawFactor k x v j (t+1) = 1 := by
  by_cases h : together k x v (t+1)
  · rw [rawFactor,if_pos (.inr h)]
  have obs : directObservation (Event.path k x) (Event.path k v) t true := by
    change (Event.path k v).site (t+1) = Sibling (Event.path k x) t
    unfold together at same h
    rw [Path.follows,Path.follows,same] at h
    rw [Path.follows,same,Sibling]
    cases hx : (Event.path k x).dir t <;> cases hv : (Event.path k v).dir t <;>
      simp [hx,hv] at h ⊢
  simp [directCost j obs]

variable (d : Fin (j+1))
def onTrace (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)
    (d : Fin (j+1)) (i : Fin n) :=
  if seen z i (d.val+1) then rawFactor k x (y i) j (d.val+1) else 1

theorem restart_product (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    (U : Finset (Fin n)) :
    (∏ i ∈ U, onTrace k x y z d i) =
      ∏ i ∈ U ∩ (z d).2, rawFactor k x (y i) j (d.val+1) := by
  have mem (i : Fin n) : seen z i (d.val+1) ↔ i ∈ (z d).1 ∨ i ∈ (z d).2 := by
    rw [seen,←mem_union]
    exact ⟨fun ⟨_,m⟩ => m,fun m => ⟨d.isLt,m⟩⟩
  rw [←prod_subset (inter_subset_left (s₁:=U) (s₂:=(z d).2)) (f:=onTrace k x y z d)]
  · apply prod_congr rfl
    intro i hi
    exact if_pos ((mem i).mpr (.inr (mem_inter.mp hi).2))
  · intro i m out
    unfold onTrace
    split
    next h =>
      have a := ((mem i).mp h).resolve_right (fun b => out (mem_inter.mpr ⟨m,b⟩))
      exact retained_unit (center i a)
    next => rfl

theorem restart_full (center : ∀ i ∈ (z d).1, together k x (y i) d.val) :
    daily k x y z d.val ≤ ∏ i ∈ (z d).2, rawFactor k x (y i) j (d.val+1) := by
  have e := restart_product d center univ
  rw [univ_inter] at e
  exact (daily_full k x y z d.val).trans e.le

theorem restart_skip (center : ∀ i ∈ (z d).1, together k x (y i) d.val)
    {i : Fin n} (h : mayWaive k x y z i d.val) :
    daily k x y z d.val ≤ ∏ q ∈ (z d).2.erase i, rawFactor k x (y q) j (d.val+1) := by
  have e := restart_product d center (univ.erase i)
  have eq : univ.erase i ∩ (z d).2 = (z d).2.erase i := by ext; simp
  rw [eq] at e
  exact (daily_skip k x y z d.val h).trans e.le

#print axioms restart_full
#print axioms restart_skip
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
