import Uniform2754ChainLateProofDpShape
import Uniform2754ChainLateProofDpCrowdFee
import Uniform2754ChainLateProofDpSurviving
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

theorem pay_modes (R : Sample n j → E → Prop) (cost : E → ℚ)
    (U : Finset (Sample n j)) (b : Node n j) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (shape : Shape k t b x y) (rebate : Bool)
    (v : Finset (Fin n) → ℕ → ℚ)
    (single : b.pair = none → ∀ S ⊆ b.live, ∀ c,
      Pays R cost ((surviving U t b.live S).filter (turnsAt t b.live c (liveBits S c)))
        (boxMass (fixedTurn b.cell.target t c) (fixLanes b.cell.lane t b.live (liveBits S c)) *
          v S 0))
    (paired : ∀ q, b.pair = some q → ∀ S ⊆ b.live, ∀ s : Bool × Bool × Bool,
      let a := Event.turn x (t-1)
      let L := insert (q a) (insert (q (!a)) b.live)
      let f := pairBits S (q a) (q (!a)) s
      Pays R cost ((surviving U t b.live S).filter (turnsAt t L s.1 f))
        (boxMass (fixedTurn b.cell.target t s.1) (fixLanes b.cell.lane t L f) *
          pairCost a rebate (fun m => v S m.val) s.1 s.2.1 s.2.2)) :
    Pays R cost U (boxMass b.cell.target b.cell.lane *
      ((∑ S ∈ b.live.powerset, modeSum b.history.pending rebate (v S)) / 2^b.live.card)) := by
  refine pay_survivors R cost U t b.live _ (fun S => modeSum b.history.pending rebate (v S)) ?_
  intro S sub
  have surv : ∀ d ∈ surviving U t b.live S, surviveSet t b.live d = S :=
    fun _ m => (mem_filter.mp m).2
  rw [shape.pend]
  cases pair : b.pair with
  | none =>
    change Pays _ _ _ (_ * (modeSum false _ _ / _))
    rw [←mode_mean false,if_neg (by decide)]
    exact pay_single R cost _ _ _ x y ht b.live S shape.target surv
      (fun i hi => shape.lanes i (mem_union.mpr (.inl hi))) _ (single pair S sub)
  | some q =>
    let a := Event.turn x (t-1)
    obtain ⟨ne,off⟩ := shape.pair q pair
    have diff : q a ≠ q (!a) := by cases a; exact ne; exact ne.symm
    refine pay_pair R cost _ _ _ x y ht b.live S shape.target surv _ _ diff
      (off a) (off (!a)) ?_ a rebate (v S) (paired q pair S sub)
    intro i hi
    apply shape.lanes
    rw [pair,ordered_set q a]
    simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
    tauto

#print axioms pay_modes
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
