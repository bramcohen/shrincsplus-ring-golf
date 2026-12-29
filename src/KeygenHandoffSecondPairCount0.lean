import KeygenHandoffSecondPairSlot

/-! Statement and proofs; built by the lead before landing.

After the keygen handoff, the second pair has no hash block between its start 0x48f7f8 and its slot. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_count0 {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t)
    (start : TopHash.start t = 0x48f7f8) :
    (TopHash.start t).toNat + 32 * 0 = (TopHash.slot t).toNat := by
  rw [start, a.second_pair_slot f b] <;> rfl

#print axioms Handoff0.second_pair_count0
end Alias29.U2752.KeygenPath
