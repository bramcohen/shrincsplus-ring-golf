import Uniform2754ChainLateProofDpTurns
import Uniform2754ChainLateProofDpBox
import Uniform2754ChainLateProofDpPaymentCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

def turnsAt (t : ℕ) (C : Finset (Fin n)) (turn : Bool) (bits : Fin n → Bool)
    (d : Sample n j) :=
  Event.turn d.1 t = turn ∧ ∀ i ∈ C, Event.turn (d.2.1 i) t = bits i

theorem pay_turns (R : Sample n j → E → Prop) (cost : E → ℚ) (U : Finset (Sample n j))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (S : Finset B) (turn : B → Bool) (bits : B → Fin n → Bool) (w : B → ℚ)
    (hit : ∀ d ∈ U, ∃ s ∈ S, turnsAt t C (turn s) (bits s) d)
    (part : ∀ s ∈ S, Pays R cost (U.filter (turnsAt t C (turn s) (bits s)))
      (boxMass (fixedTurn X t (turn s)) (fixLanes Y t C (bits s)) * w s)) :
    Pays R cost U (boxMass X Y * ((∑ s ∈ S, w s) * (1/2)^(C.card+1))) := by
  let F := fun s => U.filter (turnsAt t C (turn s) (bits s))
  have cover (d : Sample n j) (m : d ∈ U) : ∃ s ∈ S, d ∈ F s := by
    obtain ⟨s,hs,h⟩ := hit d m
    exact ⟨s,hs,mem_filter.mpr ⟨m,h⟩⟩
  refine (Pays.sum S F (fun s => boxMass (fixedTurn X t (turn s))
    (fixLanes Y t C (bits s)) * w s) cover part).mono Subset.rfl ?_
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro s _
  unfold boxMass
  rw [prefix_half _ _ ht eq,lanes_half _ _ ht _ lanes,pow_succ (1/2:ℚ) C.card]
  exact le_of_eq (by ring)

#print axioms pay_turns
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
