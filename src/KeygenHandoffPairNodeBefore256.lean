import KeygenHandoffPairSlot256

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair, the 64-byte frame at the frame register ends before the slot word. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_node_before256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (pair : HT3.Launch.FirstPair .keygen s w) (safe : HT3.Launch.PairKept s w) :
    (w.getReg .x4).toNat + 64 ≤ (TopHash.slot w).toNat := by
  rw [pair.frame,a.pair_slot256 pair safe]
  decide

#print axioms Handoff0.pair_node_before256
end Alias29.U2752.KeygenPath
