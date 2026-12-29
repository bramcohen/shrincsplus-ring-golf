import KeygenHandoffFinish257AtFourth
import HT3LiveSecondPairSlot

/-! Statement and proofs; built by the lead before landing.

After the keygen handoff, the second pair after the fourth seek has the slot word 0x48f7f8. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_slot {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.slot t = 0x48f7f8 :=
  b.slot_of_word (a.finish257_at_fourth f)

#print axioms Handoff0.second_pair_slot
end Alias29.U2752.KeygenPath
