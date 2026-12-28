import VerifierPassingSaved
import VerifierPassingLeafRun

/-! Statement and proofs; built by the lead before landing.

A passing layer ends in the state after the layer: the saved fields carried to the end of the
evaluated leaf and the tree entry premises, both from the draw state, the first plain stage, the pair
walk and the completed leaf. The answer of the leaf stays generic. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
set_option autoImplicit false

variable {z s y : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem After.of_leaf {kg sg : Image} {input : ShrincsGolf.Input size .verify}
    (hz : z = initialState (submission kg sg image) .verify input)
    {u v : MachineState} {h : Hash} {p : Keygen.RootPackets.Pair}
    {vd : Uniform2752.CountScreen.Draw.Entry l.val} {ans : LeafDispatch.Answer}
    (d : Before z pk a w l s) (fp : FirstPlain.Done s u h a w l p vd)
    (pe : PairsEnd.Done s u y h a w l vd) (ld : Leaf.Done s y v l ans) :
    After z pk a w l v :=
  ⟨Saved.after_leaf d pe ld, tree_of_leaf hz d fp pe ld⟩

#print axioms After.of_leaf
end Alias29.U2752.Verifier.LayerBudget
