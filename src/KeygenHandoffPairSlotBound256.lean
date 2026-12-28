import KeygenHandoffPairSlot256

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair, the slot word plus 32 stays within the memory bound. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_slot_bound256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (pair : HT3.Launch.FirstPair .keygen s w) (safe : HT3.Launch.PairKept s w) :
    (TopHash.slot w).toNat + 32 ≤ 0x830000 := by
  rw [a.pair_slot256 pair safe]
  decide

#print axioms Handoff0.pair_slot_bound256
end Alias29.U2752.KeygenPath
