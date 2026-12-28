import VerifierPassingPrefix

/-! Statement and proofs; built by the lead before landing.

The block count of the composed run of a passing prefix is one plus the number of draws of the layer:
the calls of the first plain stage and the remaining pairs add up to the number of draws, by
FirstPlain.Pass.total (VerifierPlainCosts:65), a theorem about Pass and not one of its fields. The states,
steps and ordinary cost are those of the composed run. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
open FirstPlain (remaining)
set_option autoImplicit false

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem Before.prefix_blocks {kg sg : Image} {input : ShrincsGolf.Input size .verify} {h : Hash}
    (hz : z = initialState (submission kg sg image) .verify input)
    (d : Before z pk a w l s) {p : Pair} {v : Uniform2752.CountScreen.Draw.Entry l.val}
    (e : DrawEntry.Entry s a l p) (valid : FirstPlain.Pass w l (FirstPlain.bits h a l p) v) :
    ∃ u y, FirstPlain.Done s u h a w l p v ∧ PairsEnd.Done s u y h a w l v ∧
      Unary.Run h s y
        (FirstPlain.steps l (FirstPlain.bits h a l p) v +
          (Pairs.cost l + 1 + (546 + 21 * remaining l v)))
        (FirstPlain.ordinary l (FirstPlain.bits h a l p) v +
          (Pairs.cost l + 1 + (546 + 23 * remaining l v)))
        (1 + Uniform2752.CountScreen.newV l.val) := by
  obtain ⟨u,y,fp,pe,run⟩ := d.prefix_run hz e valid
  have total := valid.total
  rw [show 1 + Uniform2752.CountScreen.newV l.val =
    1 + FirstPlain.calls l v + remaining l v by omega]
  exact ⟨u,y,fp,pe,run⟩

#print axioms Before.prefix_blocks
end Alias29.U2752.Verifier.LayerBudget
