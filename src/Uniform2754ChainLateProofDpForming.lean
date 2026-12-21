import Uniform2754ChainLateProofDpFlags
import Uniform2754ChainLateProofTraceSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
open CensusDp
variable {r : Fin n → ℕ}

theorem forming_iff (plan : admissibleStops k x y a r) (d : Fin j) :
    forming (encode k x y a) d.val ↔ ∃ q, a d = .inr q := by
  constructor
  · rintro ⟨h,big⟩
    change 1 < (restart k x y a (d.val+1)).card at big
    obtain ⟨e,m,p⟩ := (pending_iff plan _).mp big
    rwa [show d = e from Fin.ext (Nat.succ.inj m.symm)]
  · intro p
    exact ⟨Nat.succ_lt_succ d.isLt,(pending_iff plan _).mpr ⟨d,rfl,p⟩⟩

theorem flags_schedule (plan : admissibleStops k x y a r) (d : Fin j)
    (extra active : Bool) (ex : extra = dayExtra k x y (encode k x y a) d.val)
    (act : (restart k x y a d.val).card ≠ 0 ∨ (∃ q, a d = .inr q) ↔ extra ∨ active) :
    stepFlags (startDate j) (CensusDp.base j) d.val (retained k x y a d.val).card
      (flagsAt k x y (encode k x y a) d.val) extra active =
        flagsAt k x y (encode k x y a) (d.val+1) := by
  refine flags_step (encode k x y a) d.castSucc extra active ex ?_
  rw [Fin.val_castSucc,forming_iff plan d]
  exact act

#print axioms flags_schedule
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
