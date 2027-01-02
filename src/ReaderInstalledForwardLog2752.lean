import ReaderInstalledForward2752
import ReaderInstalledSeed2752
import SignLogRingReadRaw2752

/-! See ReaderInstalledProducer2752 §21. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

structure ForwardColumnStart (h : Hash) (s t : MachineState) (i j n : ℕ) : Prop
    extends ColumnStart h s t i j n where
  actual : s.getReg .x31 ≠ 0 → SeedRead h (enter.res.toState s) t ∧
    (enter.res.toState s).getReg .x4 = w (initial i j)

structure ForwardColumnWay (h : Hash) (d j i n : ℕ) (s t : MachineState) : Prop where
  site : Site d j i n s
  frame : Frame s t
  want : t.getReg .x29 = s.getReg .x29
  guard : t.getReg .x31 = s.getReg .x31
  radix : ColumnInput d j s → t.getReg .x3 = 131
  steps : ∃ a e, ForwardColumnStart h s a i j n ∧ Hold s a ∧ Hold a e ∧
    t = save.res.toState e ∧
    (s.getMem 4112 = 0 → ForwardSeries h a e (initial i j) n j)

inductive ForwardLine (h : Hash) (d j n : ℕ) (s : MachineState) : ℕ → MachineState → Prop
  | zero : ForwardLine h d j n s 0 s
  | succ {i : ℕ} {u t : MachineState} : ForwardLine h d j n s i u →
      ForwardColumnWay h d j i n u t → ForwardLine h d j n s (i+1) t

structure ForwardRowWay (h : Hash) (d j : ℕ) (s t : MachineState) : Prop where
  frame : Frame s t
  turn : ∃ a e, a.mem = s.mem ∧ LogCharge.Tags j s a ∧ t.mem = e.mem ∧
    ForwardLine h d j (degree s j) a (width d j) e ∧ (RowInput d j s → RowResult s t j)

inductive ForwardDescentLog (h : Hash) (d : ℕ) : ℕ → MachineState → MachineState → Prop
  | done {s : MachineState} : ForwardDescentLog h d 0 s s
  | step {k : ℕ} {s u t : MachineState} : ForwardRowWay h d (k+2) s u →
      ForwardDescentLog h d k u t → ForwardDescentLog h d (k+1) s t

end Alias29.U2752.Signer.Scan.RingRows.Twin
