import Uniform2754ChainLateProofDpRouteFlags
import Uniform2754ChainLateProofDpOutput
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

theorem pending_size {t : ℕ} (plan : admissibleStops k x y a r) :
    (1 < (restart k x y a t).card) ↔ (pending a t).Nonempty := by
  rw [pending_iff plan t]
  constructor
  · rintro ⟨d,e,q,h⟩
    exact ⟨q false,pending_mem.mpr ⟨d,e,q,h,false,rfl⟩⟩
  · rintro ⟨i,m⟩
    obtain ⟨d,e,q,h,_⟩ := pending_mem.mp m
    exact ⟨d,e,q,h⟩

theorem action_pending {d : Fin j} {act : Action n}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    act.nextPair.isSome = decide (1 < (restart k x y a (d.val+1)).card) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,pending_iff plan _,Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,eq⟩
    obtain ⟨e,s,p⟩ := (takes_pair h q).mp eq
    exact ⟨e,s,q,p⟩
  · rintro ⟨e,s,q,p⟩
    exact ⟨q,(takes_pair h q).mpr ⟨e,s,p⟩⟩

theorem action_flags {d : Fin j} {act : Action n} {pend : Bool}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (pe : pend = true ↔ (pending a d.val).Nonempty) :
    stepFlags (startDate j) (CensusDp.base j) d.val (retained k x y a d.val).card
      (flagsAt k x y (encode k x y a) d.val) (act.hasExtra pend) act.active =
        flagsAt k x y (encode k x y a) (d.val+1) :=
  flags_schedule plan d _ _ (takes_extra plan h pe) (takes_active plan h pe)

#print axioms action_pending
#print axioms action_flags
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
