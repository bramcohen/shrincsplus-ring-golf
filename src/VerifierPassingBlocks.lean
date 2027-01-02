import VerifierLayerRun
import VerifierPassingLeafRun
import VerifierPassingCompose
import VerifierLayerBudget
namespace Alias29.U2752.Verifier.LayerBudget
section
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
end
section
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
open VerifyPlan (candidate)
open FirstPlain (remaining)
set_option autoImplicit false

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

theorem Before.compose_blocks {kg sg : Image} {input : ShrincsGolf.Input size .verify} {h : Hash}
    (hz : z = initialState (submission kg sg image) .verify input)
    (d : Before z pk a w l s) {p : Pair} {vd : Uniform2752.CountScreen.Draw.Entry l.val}
    (e : DrawEntry.Entry s a l p) (valid : FirstPlain.Pass w l (FirstPlain.bits h a l p) vd) :
    ∃ u y v, FirstPlain.Done s u h a w l p vd ∧ PairsEnd.Done s u y h a w l vd ∧
      Leaf.Done s y v l
        (evalWithAnswerFn h (Leaf.packet s w l (PairsEnd.endpoints h a w l vd)).run) ∧
      After z pk a w l v ∧
      Unary.Run h s v
        (FirstPlain.steps l (FirstPlain.bits h a l p) vd +
          (Pairs.cost l + 1 + (546 + 21 * remaining l vd)) + (Leaf.cost l).steps)
        (FirstPlain.ordinary l (FirstPlain.bits h a l p) vd +
          (Pairs.cost l + 1 + (546 + 23 * remaining l vd)) +
          ((Leaf.cost l).cycles - 130 * candidate.leaf l))
        (blocks l) := by
  obtain ⟨u,y,v,fp,pe,ld,run⟩ := d.compose_run hz e valid
  have total := valid.total
  have count : 1 + FirstPlain.calls l vd + remaining l vd + candidate.leaf l = blocks l := by
    unfold blocks
    omega
  rw [count] at run
  exact ⟨u,y,v,fp,pe,ld,After.of_leaf hz d fp pe ld,run⟩
end
end Alias29.U2752.Verifier.LayerBudget
