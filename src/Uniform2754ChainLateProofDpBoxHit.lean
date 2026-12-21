import Uniform2754ChainLateProofDpActionBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem restrict_hit {d : Fin j} {act : Action n} (plan : admissibleStops k x y a r)
    (route : takes k x y a d act) (Y : Fin n → Ticket → Prop) (mem : ∀ i, Y i (y i)) :
    ∀ i, act.restrict k Y d.val ((Event.path k x).site d.val) (Event.turn x d.val) i (y i) := by
  intro i
  have obs := plan.1 d
  cases act with
  | idle => exact mem _
  | single l center hit =>
    rw [route.2.1,positiveAt] at obs
    rw [Action.restrict]
    by_cases e : i = l
    · subst i
      rw [Function.update_self]
      obtain ⟨pos,turn⟩ := direct_direction obs.1 center route.2.2
      exact ⟨⟨mem _,pos⟩,turn⟩
    · rw [Function.update_of_ne e]
      exact mem _
  | duo q =>
    rw [route.2,positiveAt] at obs
    let c := Event.turn x d.val
    have both (b : Bool) : duoLane k Y d.val ((Event.path k x).site d.val) c q b (y (q b)) :=
      ⟨mem _,pairFixed (obs b).1 (obs b).2⟩
    rw [Action.restrict]
    by_cases e : i = q (!c)
    · subst i
      rw [Function.update_self]
      exact both _
    rw [Function.update_of_ne e]
    by_cases u : i = q c
    · subst i
      rw [Function.update_self]
      exact both _
    rw [Function.update_of_ne u]
    exact mem _

theorem restrict_ticket {d : Fin j} {act : Action n} (hj : j < 44) (u : Ranks (Fin n))
    (plan : admissibleStops k (rerank k x u.2) (rerankBucket k y u) a r)
    (route : takes k (rerank k x u.2) (rerankBucket k y u) a d act)
    (Y : Fin n → Ticket → Prop) (mem : ∀ i, Y i (y i))
    (all : ∀ i, stableAt k (d.val+1) (Y i))
    (fresh : ∀ i ∈ act.newLanes, stableAt k d.val (Y i)) :
    ∀ i, act.restrict k Y d.val ((Event.path k x).site d.val) (Event.turn x d.val) i (y i) := by
  have hi := d.isLt
  have pref (i : Fin n) : pathPrefix k (y i) (d.val+1) (rerankBucket k y u i) :=
    fun l hl => swapSite k (y i) (fun b => u.1 b i) l (by omega)
  have h := restrict_hit plan route Y (fun i => all i _ _ (mem i) (pref i))
  rw [swapSite k x u.2 d.val (by omega),swap_turn k x u.2 d.val (by omega)] at h
  intro i
  exact restrict_stable k Y _ _ _ act all fresh i _ _ (h i) (fun l hl => (pref i l hl).symm)

#print axioms restrict_hit
#print axioms restrict_ticket
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
