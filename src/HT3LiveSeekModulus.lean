import HT3LiveSeekParent

/-! Statement and proofs; built by the lead before landing.

A kept search state with the same frame register has the same hash modulus word. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.tip_modulus_eq {s t : MachineState} (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4) :
    TopHash.modulus t = TopHash.modulus s := by
  have read (q : Word) : t.getMem q = s.getMem q := congrFun k.mem q
  unfold TopHash.modulus
  rw [k.tip_parent_eq pos, read]

#print axioms Kept.tip_modulus_eq
end Alias29.U2752.TopSeek
