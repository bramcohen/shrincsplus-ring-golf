import Uniform2752JoinSweepCursor

/-! Keep the actual pair links for every internal node in the completed suffix. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open Signer.Scan.RingRows (Run)
open TopBatch (w small)
open TopSeek (loc)
open LowerSeek (matchedIndex)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def Edges (l : Layer) (child : Nat → Child) (j : Nat) (s : MachineState) :=
  2*j+1 < count l → JoinPick.Links s (child j).start
    (child (2*j)) (child (2*j+1)) (JoinAction.slots (child j))

def Forest (l : Layer) (child : Nat → Child) (j : Nat) (s : MachineState) :=
  ∀ i, j < i → i < count l → Edges l child i s

variable {l : Layer} {child : Nat → Child} {label : Nat → Nat} {s t : MachineState}
  {j i : Nat}

theorem Edges.move (h : Edges l child i s) (live : Saved l i s (label i) (child i))
    (step : Move l j s t) (lt : j < i) (hi : i < count l) : Edges l child i t := by
  intro inner
  have := count_le l
  have low : 0xc0000 ≤ (child i).start := by rw [live.position];exact (list_span hi.le).1
  have afterList : buffer l j+8*capacity l j ≤ (child i).start := by
    rw [live.position];exact separation lt hi
  have data := step.outside.band (j := buffer l i) (by omega : 0x2060 ≤ (child i).start)
    (.inr (by unfold base;omega)) (.inr afterList)
  have := room hi
  exact (h inner).move data (by omega) live.result.aligned live.result.room

theorem Forest.push (h : Forest l child (j+1) s) (live : Suffix l child label (j+1) s)
    (step : Move l (j+1) s t) (current : Edges l child (j+1) t) : Forest l child j t := by
  intro i lt hi
  by_cases eq : i = j+1
  · subst i;exact current
  exact (h i (by omega) hi).move (label := label) (live i (by omega) hi) step (by omega) hi

#print axioms Forest.push
end
end Alias29.U2752.JoinSweep
