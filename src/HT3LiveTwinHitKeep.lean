import TopTwinsProbe

/-! Statement and proofs; built by the lead before landing.

A marked twin scan state agrees with the earlier state at every address other than the two label words. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Marked.keep_other {s t : MachineState} {p : Word} (mark : Marked s t p) (q : Word)
    (fresh : q ≠ s.getReg .x8 + 24) (old : q ≠ p + 24) : t.getMem q = s.getMem q := by
  rw [mark.2 q,if_neg fresh,if_neg old]

#print axioms Marked.keep_other
end Alias29.U2752.TopTwins
