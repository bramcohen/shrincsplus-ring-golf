import VerifierLayerRun
import VerifierPassingLayer

/-! Statement and proofs; built by the lead before landing.

For a layer started at a state before its draw, a given draw entry whose pair passes the first plain
checks gives the first plain stage and the end of the pair walk, together with the composed exact
run from the draw state to the leaf entry: the plain stage followed by the pairs, with the sums of
their steps, ordinary cycles and blocks. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
open FirstPlain (remaining)
set_option autoImplicit false

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem Before.prefix_run {kg sg : Image} {input : ShrincsGolf.Input size .verify} {h : Hash}
    (hz : z = initialState (submission kg sg image) .verify input)
    (d : Before z pk a w l s) {p : Pair} {v : Uniform2752.CountScreen.Draw.Entry l.val}
    (e : DrawEntry.Entry s a l p) (valid : FirstPlain.Pass w l (FirstPlain.bits h a l p) v) :
    ∃ u y, FirstPlain.Done s u h a w l p v ∧ PairsEnd.Done s u y h a w l v ∧
      Unary.Run h s y
        (FirstPlain.steps l (FirstPlain.bits h a l p) v +
          (Pairs.cost l + 1 + (546 + 21 * remaining l v)))
        (FirstPlain.ordinary l (FirstPlain.bits h a l p) v +
          (Pairs.cost l + 1 + (546 + 23 * remaining l v)))
        (1 + FirstPlain.calls l v + remaining l v) := by
  obtain ⟨u,fp,r₁⟩ := FirstPlain.advance e d.records valid
  obtain ⟨y,pe,r₂⟩ := PairsEnd.run fp e d.records (d.selectors hz)
  exact ⟨u,y,fp,pe,r₁.trans r₂⟩

#print axioms Before.prefix_run
end Alias29.U2752.Verifier.LayerBudget
