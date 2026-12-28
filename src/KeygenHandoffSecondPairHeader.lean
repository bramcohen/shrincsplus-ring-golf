import HT3LiveSecondPairHeaderRead
import KeygenHandoffHeader257AtFourth

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the second pair state has the installed header word 0x13200. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.second_pair_header {sk : SecretKey} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : Handoff0 sk s) (f : FourthSeek .keygen h s v k) (b : SecondPair .keygen h s v t) :
    TopHash.header t = 0x13200 := by
  unfold TopHash.header
  rw [b.frame]
  exact b.header_read.trans (a.header257_at_fourth f)

#print axioms Handoff0.second_pair_header
end Alias29.U2752.KeygenPath
