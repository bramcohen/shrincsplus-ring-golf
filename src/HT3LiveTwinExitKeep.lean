import HT3LiveTwinOutcomeKeep
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the exit of a twin scan of any length, memory is as it was at every address other than the END word,
the fresh label word and the label word of each earlier record. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Exit.keep_other {s t : MachineState} {n : Nat} {base : Word} (out : Exit s t n base) (q : Word)
    (ne : q ≠ s.getReg .x4) (fresh : q ≠ s.getReg .x8 + 24)
    (old : ∀ i, i < n → q ≠ TopTwins.slot s i + 24) : t.getMem q = s.getMem q := by
  obtain ⟨u,scan,_,rest⟩ := out.scan
  exact (rest q ne).trans (scan.keep_other q fresh old)

#print axioms Exit.keep_other
end Alias29.U2752.TopTwins
