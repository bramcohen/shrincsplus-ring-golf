import Uniform2752JoinSibling
import Uniform2752JoinTransfer
import SignLowerRange

/-! Index the completed suffix by the actual installer addresses.
Each new return moves x4 down one frame, past all previously saved nodes. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinNode (Returned Transfer)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def start (l : Layer) (j : Nat) := (lists l j).toNat
def buffer (l : Layer) (j : Nat) := start l j + 64*capacity l j

structure Saved (l : Layer) (j : Nat) (s : MachineState) (m : Nat) (c : Child) : Prop where
  result : Returned s (base j) (buffer l j) m c
  position : c.start = start l j
  size : c.batch.length ≤ capacity l j

abbrev Move (l : Layer) (j : Nat) (s t : MachineState) :=
  Transfer s t (seekPC l) (base j) (start l j) (buffer l j) (capacity l j)

variable {s t : MachineState} {l : Layer} {j i m : Nat} {c : Child}

theorem end_eq (h : j < count l) : buffer l j + 8*capacity l j = start l (j+1) := by
  unfold buffer start
  rw [list_step h]
  omega

theorem earlier (h : j ≤ i) (lim : i ≤ count l) : start l j ≤ start l i := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    have := ih (by omega)
    have step := end_eq (l := l) (j := i) (by omega)
    unfold buffer at step
    omega

theorem separation (lt : j < i) (bound : i < count l) :
    buffer l j + 8*capacity l j ≤ start l i := by
  rw [end_eq (lt.trans bound)]
  exact earlier lt bound.le

theorem room (hi : j < count l) : buffer l j + 8*capacity l j ≤ 2^24 := by
  rw [end_eq hi,start]
  exact (list_span (j := j+1) hi).2.1.trans (by decide)

theorem Saved.move (ok : Saved l i s m c) (step : Move l j s t)
    (lt : j < i) (hi : i < count l) : Saved l i t m c := by
  have lim := count_le l
  have lo : 0xc0000 ≤ start l j := (list_span (lt.trans hi).le).1
  have al : buffer l i%4 = 0 := by
    unfold buffer start
    have := (list_span hi.le).2.2
    omega
  have endLe := room hi
  have := ok.size
  refine ⟨ok.result.later step.outside ?_ ?_ ?_ ?_ ?_ ?_ al (by omega),ok.position,ok.size⟩
  · unfold base;omega
  · unfold base;omega
  · unfold base;omega
  · unfold base;omega
  · unfold buffer;omega
  · rw [ok.position];exact separation lt hi

def Suffix (l : Layer) (child : Nat → Child) (label : Nat → Nat) (j : Nat) (s : MachineState) :=
  ∀ i, j < i → i < count l → Saved l i s (label i) (child i)

theorem Suffix.push {child : Nat → Child} {label : Nat → Nat}
    (h : Suffix l child label (j+1) s) (step : Move l (j+1) s t)
    (current : Saved l (j+1) t (label (j+1)) (child (j+1))) :
    Suffix l child label j t := by
  intro i lt hi
  by_cases eq : i = j+1
  · subst i;exact current
  exact (h i (by omega) hi).move step (by omega) hi

#print axioms Suffix.push
end
end Alias29.U2752.JoinSweep
