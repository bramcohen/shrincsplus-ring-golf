import ReaderPassingPlain2752
import ReaderPassingDraw2752

/-! The first bank of endpoints and all requests through PC 9212.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open LayerFields (combined marks)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {k : Fin 4}
variable {s t o u : MachineState} {a : Accepted} {p : Pair} {h : Hash}
  {l : Fin 4} {w : Wire.Sig2752 k} {v : Draw.Entry l.val}

private theorem calls_result (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (valid : Pass w l (bits h a l p) v) (d : LayerDraw.Decoded s t l (bits h a l p) v)
    (ready : LayerCheck.Ready s t o l v) (done : Plain.Done s o u l (endpoints h a w l v))
    (kept : Unpack.Records u w) : Done s u h a w l p v := by
  have f := (of_check d ready.mem).plain done
  obtain ⟨tree,leaf,_⟩ := e.data.address l
  have low := ready.lo
  have high := ready.hi
  rw [LayerFields.sibling r.fixed] at low high
  refine ⟨f,valid,done.pc,?_,kept,f.data e.data,
    (done.regs _ (by decide)).trans ready.ptr,(done.regs _ (by decide)).trans ready.index,
    ?_,(done.regs _ (by decide)).trans (ready.tree.trans tree),
    (done.mem _ (by decide) (.inl (by decide))).trans low,
    (done.mem _ (by decide) (.inl (by decide))).trans high,?_,⟨t,o,d,ready,done⟩⟩
  · rw [← tree]
    exact done.bank
  · rw [done.regs .x26 (by decide),ready.leaf,leaf]
  · intro i
    have := (Plain.size l).2
    refine (done.mem _ (.inr ?_) (.inr ?_)).trans (ready.word i)
    all_goals rw [BitVec.toNat_ofNat, RankFront.output]; omega

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

def drawCalls (h : Hash) (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4)
    (p : Pair) (v : Draw.Entry l.val) :=
  DrawEntry.request a l p :: Plain.columnCalls h l v
    (fun i => ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,i⟩)
    (marks w l) (layer l.val).plain

theorem advance_calls (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (valid : Pass w l (bits h a l p) v) :
    ∃ u, Done s u h a w l p v ∧ PrefixCalls h image s u (drawCalls h a w l p v) := by
  obtain ⟨t,d,draw⟩ := e.draw.decode_calls e.data.bank h (v := v)
    (by rw [e.query]; exact valid.decoded)
  rw [e.query] at d draw
  have small := valid.small
  rw [← LayerFields.sibling r.fixed] at small
  obtain ⟨o,st,ready⟩ := LayerCheck.advance d (LayerFields.quotient r.fixed l).2 small valid.cover
  have f := LayerFields.inputs r.fixed e.draw.toInput d ready
  obtain ⟨u,done,run⟩ := Plain.plain_calls f h
  have kept := LayerFields.retain r d ready done
  rw [ends e.data] at done
  have adr : Plain.address s l = fun i =>
      ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,i⟩ := by
    obtain ⟨tree,leaf,_⟩ := e.data.address l
    funext i
    rw [Plain.address,tree,leaf]
  rw [adr] at run
  exact ⟨u,calls_result e r valid d ready done kept,draw.trans ((steps_calls h st).trans run)⟩

#print axioms advance_calls
end Alias29.U2752.Verifier.FirstPlain
