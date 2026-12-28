import VerifierLayerRun

/-! Statement and proofs; built by the lead before landing.

The saved fields of the draw state are carried through the pair walk and the evaluated leaf: the
completed leaf changes no word of the saved area, so the saved fields hold at the leaf end state. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
set_option autoImplicit false

variable {z s y : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem Saved.after_leaf {u v : MachineState} {h : Hash} {vd : Uniform2752.CountScreen.Draw.Entry l.val}
    {ans : LeafDispatch.Answer} (d : Before z pk a w l s)
    (pe : PairsEnd.Done s u y h a w l vd) (ld : Leaf.Done s y v l ans) :
    Saved z pk a w v :=
  (d.toSaved.pairsEnd pe).keep fun q hq => ld.mem q (hq.imp_right (le_trans (by decide)))

#print axioms Saved.after_leaf
end Alias29.U2752.Verifier.LayerBudget
