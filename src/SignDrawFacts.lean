import VerifierPlainLoader
import VerifierBudgetFrames

/-! Statement and proofs; built by the lead before landing.

At the first HT0 draw reached from the initial state of the verifier, the two facts that the layer
proofs consume are available at once: the exact ordered draw entry on the owner labels, and the
budget `Before` the layer zero with the original public key. -/
namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
set_option autoImplicit false

theorem draw_facts {kg sg : Image} {s : MachineState} {input : ShrincsGolf.Input size .verify}
    {h : Hash} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
    (r : LoadedPath.AtDraw (initialState (submission kg sg image) .verify input) s input a w h) :
    DrawEntry.Entry s a 0 (LoadedPath.labels a w h) ∧
      LayerBudget.Before (initialState (submission kg sg image) .verify input) input.2.1 a w 0 s :=
  ⟨FirstPlain.entry r, LayerBudget.start r⟩

#print axioms draw_facts
end Alias29.U2752.Verifier
