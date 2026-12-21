import Uniform2754ChainLateProofDpResolvedCode
import Uniform2754ChainLateProofDpPick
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

def Action.newCount (C : Finset (Fin n)) : Action n → ℕ
  | .idle => 0
  | .single i _ _ => addition C i
  | .duo q => addition C (q false) + addition C (q true)

def Action.hasExtra (pending : Bool) : Action n → Bool
  | .single _ center hit => pending || !(center || hit)
  | _ => pending

def Action.active : Action n → Bool
  | .idle => false
  | _ => true

def Action.output (j t : ℕ) (h : Hist) (i m added : ℕ) (act : Action n) :=
  out j t h (joined i m + act.extraLive) added act.nextPair.isSome
    (act.hasExtra h.pending) act.active (act.code h.live i (h.pending && m = 0))

theorem Action.count_card (C : Finset (Fin n)) (act : Action n)
    (ne : ∀ q, act = .duo q → q false ≠ q true) :
    (C ∪ act.started).card = C.card + act.newCount C := by
  have empty : pairSet (n:=n) none = ∅ := by simp [pairSet]
  cases act with
  | idle => simp [started,newLanes,nextPair,empty,newCount]
  | single i c u => simpa [started,newLanes,nextPair,empty,newCount] using addition_card C i
  | duo q =>
    have eq : pairSet (some q) = {q false,q true} := by
      ext i
      simp [pairSet,Bool.exists_bool,eq_comm]
    simpa [started,newLanes,nextPair,eq,newCount] using addition_pair C _ _ (ne q rfl)

theorem output_count {d : Fin j} {act : Action n} (plan : admissibleStops k x y a r)
    (h : takes k x y a d act) {l : ℕ} (lo : l ≤ d.val) :
    (counted k x y a l (d.val+1)).card =
      (counted k x y a l d.val).card + act.newCount (counted k x y a l d.val) := by
  rw [takes_count plan h lo]
  apply Action.count_card
  rintro q rfl
  exact (pairRestart plan d h.2).1

#print axioms output_count
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
