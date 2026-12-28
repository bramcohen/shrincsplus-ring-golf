import KeygenHandoffPairSlot256

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair, when the start word is 0x48f450, the start word plus
zero entries of 32 bytes is the slot word. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_count256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (pair : HT3.Launch.FirstPair .keygen s w) (safe : HT3.Launch.PairKept s w)
    (start : TopHash.start w = 0x48f450) :
    (TopHash.start w).toNat + 32 * 0 = (TopHash.slot w).toNat := by
  rw [start,a.pair_slot256 pair safe]
  rfl

#print axioms Handoff0.pair_count256
end Alias29.U2752.KeygenPath
