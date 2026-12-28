import KeygenHandoffFinish256
import HT3LaunchCompare2752
import HT3LaunchPartner2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair, the slot word read through the frame register is the
installed list address of frame 256. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_slot256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (pair : HT3.Launch.FirstPair .keygen s w) (safe : HT3.Launch.PairKept s w) :
    TopHash.slot w = 0x48f450 := by
  have h : (extractWord32 (s.getMem (addr 256)) 1).zeroExtend 64 = 0x48f450 := a.finish256
  rw [TopHash.slot,pair.frame,safe.mem (addr 256) (by decide) (by decide)]
  exact h

#print axioms Handoff0.pair_slot256
end Alias29.U2752.KeygenPath
