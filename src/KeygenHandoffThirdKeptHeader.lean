import KeygenHandoffThirdHeader514
import HT3LiveSeekHeader

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after a kept step from the third tip that keeps the frame register, the packet header is 0x23100. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open LeafMark (Mode)
set_option autoImplicit false

theorem Handoff0.third_kept_header {sk : SecretKey} {m : Mode} {h : Hash} {s v t : MachineState}
    (a : Handoff0 sk s) (f : ThirdSeek m h s v) (k : TopSeek.Kept v t)
    (pos : t.getReg .x4 = v.getReg .x4) :
    TopHash.header t = 0x23100 := by
  rw [k.tip_header_eq pos]
  unfold TopHash.header
  rw [f.frame]
  exact a.third_header514 f

#print axioms Handoff0.third_kept_header
end Alias29.U2752.KeygenPath
