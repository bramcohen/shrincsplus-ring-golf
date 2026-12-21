import Uniform2754IncompleteD1IdleMove
import Uniform2754IncompleteD1ActionPrice
import Uniform2754LatePrefixSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
variable {tr : Trace n j} {s : State} {i : Fin n} {p : Bool → Fin n} {visit far : Bool}

def directTest (visit far : Bool) : Check :=
  if visit then .skip else if far then .leave else .join

theorem directDecision (h : atTime tr t = some (.inl (i,visit)))
    (lift : shifted ((Event.path k x).site (t+1)) ((Event.path k (y i)).site (t+1))
      (directLift (Event.turn x t) visit far)) :
    decision k x y tr t = directTest visit far := by
  have small : (directLift (Event.turn x t) visit far).natAbs ≤ 4 := by
    rw [direct_size]
    split_ifs <;> decide
  rw [decision,h]
  simp only [central,centered_lift small lift]
  cases visit <;> cases far <;> cases e : Event.turn x t <;>
    norm_num [directTest,directLift,Bool.toNat]

theorem directPhysical (h : atTime tr t = some (.inl (i,visit)))
    (lift : shifted ((Event.path k x).site (t+1)) ((Event.path k (y i)).site (t+1))
      (directLift (Event.turn x t) visit far))
    (pend : s.pending = queued tr t) :
    physicalMove k x y tr t =
      directMove s ((survivors k x y tr t).card + (modeOf x y tr t == 2).toNat)
        (freshAt k x y tr t i) (directTest visit far) := by
  rw [physicalMove,directDecision h lift,←pend]
  simp only [addedAt,paired,h]
  rfl

theorem doublePhysical (h : atTime tr t = some (.inr p)) (pend : s.pending = queued tr t) :
    let flag := freshAt k x y tr t
    let bit := Event.turn x t
    physicalMove k x y tr t =
      doubleMove s ((survivors k x y tr t).card + (modeOf x y tr t == 2).toNat)
        (flag (p bit)) (flag (p (!bit))) := by
  simp [physicalMove,paired,decision,addedAt,h,←pend,descriptor,joined,doubleMove]

#print axioms directPhysical
#print axioms doublePhysical
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
