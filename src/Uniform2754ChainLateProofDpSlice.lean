import Uniform2754ChainLateProofDpPayModes
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpStable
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

structure TurnSlice (n : ℕ) where
  survivors : Finset (Fin n)
  joinedSet : Finset (Fin n)
  mode : ℕ
  site : Site
  turn : Bool
  bits : Fin n → Bool
  factor : ℚ

variable (t : ℕ) (b : Node n j) (s : TurnSlice n)

def activeSet (b : Node n j) := b.live ∪ pairSet b.pair

def TurnSlice.target := fixedTurn b.cell.target t s.turn

def TurnSlice.lane := fixLanes b.cell.lane t (activeSet b) s.bits

def TurnSlice.accepts (d : Sample n j) :=
  surviveSet t b.live d = s.survivors ∧ turnsAt t (activeSet b) s.turn s.bits d

def TurnSlice.mass := boxMass (s.target t b) (s.lane t b)

def paidMode (rebate : Bool) (d : Sample n j) :=
  (b.pair = none ∧ s.mode = 0 ∧ s.joinedSet = ∅ ∧ s.factor = 1) ∨
  ∃ q, b.pair = some q ∧
    let a := Event.turn d.1 (t-1)
    let v := Event.turn (d.2.1 (q a)) t
    let w := Event.turn (d.2.1 (q (!a))) t
    s.mode = (outcome a s.turn v).val ∧ s.joinedSet = pendingJoin q a s.turn v ∧
      s.factor = (paidPair a rebate s.turn v w : ℚ)

def coherent (k : Fin 3) (rebate : Bool) :=
  0 ≤ s.factor ∧ ∀ d : Sample n j, withinCell t b.cell d → s.accepts t b d →
    (Event.path k d.1).site t = s.site ∧ paidMode t b s rebate d

theorem slice_inside (d : Sample n j) (m : withinCell t b.cell d) (h : s.accepts t b d) :
    inside (s.target t b) (s.lane t b) d.1 d.2.1 := by
  refine ⟨⟨m.1.1,h.2.1⟩,?_⟩
  intro i
  unfold TurnSlice.lane fixLanes
  split
  next hi => exact ⟨m.1.2 i,h.2.2 i hi⟩
  next => exact m.1.2 i

theorem slice_off (i : Fin n) (off : i ∉ activeSet b) : s.lane t b i = b.cell.lane i :=
  if_neg off

#print axioms slice_inside
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
