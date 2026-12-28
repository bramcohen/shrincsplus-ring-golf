import KeygenHandoffPairSlot256
import TopHashStore

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the first pair, the slot word is the start of a valid 32-byte span. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false

theorem Handoff0.pair_slot_span256 {sk : SecretKey} {s w : MachineState} (a : Handoff0 sk s)
    (pair : HT3.Launch.FirstPair .keygen s w) (safe : HT3.Launch.PairKept s w) :
    TopHash.Span (TopHash.slot w) 32 := by
  rw [a.pair_slot256 pair safe]
  constructor <;> decide

#print axioms Handoff0.pair_slot_span256
end Alias29.U2752.KeygenPath
