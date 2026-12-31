import SignLogReaderFields2752
import SignPathPads

/-! Statement and proofs; built by the lead before landing.

A path word written before the strip stays a recorded word of the reader. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem path_keep {s t : MachineState} {n j v : Nat} (hn : j < n) (hj : j < 36)
    (keeps : PathWire.Keeps n s t) (pads : PathWire.SamePads s t)
    (w : Write s.mem (179-j) v) : Write t.mem (179-j) v := by
  have e : PathWire.addr (PathWire.slot j) = addr (179-j) := by
    unfold PathWire.addr PathWire.slot addr HT3.word
    congr 2
    simp only
    omega
  refine w.preserve ?_
  intro i hi
  have k := keeps j hn
  have p := pads (PathWire.slot j)
  rw [e] at k
  have p' : t.getMem (addr (179-j) + 16) = s.getMem (addr (179-j) + 16) := by
    rw [← e]
    exact p
  unfold PathWire.words at k
  have k0 := congrArg Prod.fst k
  have k1 := congrArg Prod.snd k
  simp only at k0 k1
  interval_cases i
  · simpa [MachineState.getMem] using k0
  · simpa [MachineState.getMem] using k1
  · simpa [MachineState.getMem] using p'

#print axioms path_keep
end Alias29.U2752.SignerLog.Reader
