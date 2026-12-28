import HT3LiveTwinHitKeep
import TopTwinsScan

/-! Statement and proofs; built by the lead before landing.

After a twin scan of any length, memory is as it was at every address other than the fresh label word and
the label word of each earlier record. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Outcome.keep_other {s t : MachineState} {n : Nat} (out : Outcome s t n) (q : Word)
    (fresh : q ≠ s.getReg .x8 + 24) (old : ∀ i, i < n → q ≠ TopTwins.slot s i + 24) :
    t.getMem q = s.getMem q := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,hi,_,_,mark⟩
  · exact mem q
  · exact mark.keep_other q fresh (old i hi)

#print axioms Outcome.keep_other
end Alias29.U2752.TopTwins
