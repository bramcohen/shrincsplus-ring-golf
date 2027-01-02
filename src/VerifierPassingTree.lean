import VerifierLayerRun
import VerifierPassingLeafRun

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

theorem After.of_leaf {kg sg : Image} {input : ShrincsGolf.Input size .verify}
    (hz : z = initialState (submission kg sg image) .verify input)
    {u v : MachineState} {h : Hash} {p : Keygen.RootPackets.Pair}
    {vd : Uniform2752.CountScreen.Draw.Entry l.val} {ans : LeafDispatch.Answer}
    (d : Before z pk a w l s) (fp : FirstPlain.Done s u h a w l p vd)
    (pe : PairsEnd.Done s u y h a w l vd) (ld : Leaf.Done s y v l ans) :
    After z pk a w l v :=
  ⟨Saved.after_leaf d pe ld, tree_of_leaf hz d fp pe ld⟩

end Alias29.U2752.Verifier.LayerBudget
