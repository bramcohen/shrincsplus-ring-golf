import VerifierPassingPrefix
import VerifierPassingLeafRun

/-! Statement and proofs; built by the lead before landing.

For a passing draw the composed run of the prefix extends through the evaluated leaf: the same first
plain stage, pair walk and completed leaf witnesses, and the exact run from the draw state to the
end of the leaf with the sums of the steps, ordinary cycles and blocks of the prefix and the leaf. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
open VerifyPlan (candidate)
open FirstPlain (remaining)
set_option autoImplicit false

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem Before.compose_run {kg sg : Image} {input : ShrincsGolf.Input size .verify} {h : Hash}
    (hz : z = initialState (submission kg sg image) .verify input)
    (d : Before z pk a w l s) {p : Pair} {vd : Uniform2752.CountScreen.Draw.Entry l.val}
    (e : DrawEntry.Entry s a l p) (valid : FirstPlain.Pass w l (FirstPlain.bits h a l p) vd) :
    ∃ u y v, FirstPlain.Done s u h a w l p vd ∧ PairsEnd.Done s u y h a w l vd ∧
      Leaf.Done s y v l
        (evalWithAnswerFn h (Leaf.packet s w l (PairsEnd.endpoints h a w l vd)).run) ∧
      Unary.Run h s v
        (FirstPlain.steps l (FirstPlain.bits h a l p) vd +
          (Pairs.cost l + 1 + (546 + 21 * remaining l vd)) + (Leaf.cost l).steps)
        (FirstPlain.ordinary l (FirstPlain.bits h a l p) vd +
          (Pairs.cost l + 1 + (546 + 23 * remaining l vd)) +
          ((Leaf.cost l).cycles - 130 * candidate.leaf l))
        (1 + FirstPlain.calls l vd + remaining l vd + candidate.leaf l) := by
  obtain ⟨u,y,fp,pe,r₁⟩ := d.prefix_run hz e valid
  obtain ⟨v,ld,r₂⟩ := pe.leaf_run
  exact ⟨u,y,v,fp,pe,ld,r₁.trans r₂⟩

#print axioms Before.compose_run
end Alias29.U2752.Verifier.LayerBudget
