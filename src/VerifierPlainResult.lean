import VerifierPlainFrame
import VerifierLoadedFuel

/-! The bank at PC 9212 uses the digest address and the typed marks.
No machine state enters the definition of an expected endpoint. -/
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

def endpoints (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) : PairWrite.Ends := fun i =>
  evalWithAnswerFn h (ChainDigit.ideal
    ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,i⟩
    (Plain.start l v i) (Plain.digit l v i) (marks w l i))

structure Done (s u : MachineState) (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (p : Pair) (v : Draw.Entry l.val) : Prop extends Frame s u l where
  pass : Pass w l (bits h a l p) v
  pc : u.pc = 9212
  bank : PairWrite.Bank u (DrawEntry.tree a l).toNat (endpoints h a w l v) (layer l.val).plain
  records : Unpack.Records u w
  data : DrawEntry.Data u a
  control : u.getReg .x4 = LayerDraw.row l
  index : u.getReg .x23 = BitVec.ofNat 64 l.val
  leaf : (u.getReg .x26).toNat = DrawEntry.leaf a l
  tree : u.getReg .x27 = DrawEntry.tree a l
  lo : u.getMem 4416 = nodeLo0 (BitVec.ofNat 128 (combined w l v))
  hi : u.getMem 4424 = nodeLo1 (BitVec.ofNat 128 (combined w l v))
  word : ∀ i : Fin ((layer l.val).plain + 9),
    u.getMem (BitVec.ofNat 64 (RankFront.output + 8*i.val)) = BitVec.ofNat 64 (v.word i)
  stages : ∃ t o, LayerDraw.Decoded s t l (bits h a l p) v ∧ LayerCheck.Ready s t o l v ∧
    Plain.Done s o u l (endpoints h a w l v)

variable {s t o u : MachineState} {a : Accepted} {p : Pair} {h : Hash}
  {l : Fin 4} {w : Wire.Sig2752 k} {v : Draw.Entry l.val}

theorem ends (d : DrawEntry.Data s a) (h : Hash) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) :
    Plain.ends h s l v (marks w l) = endpoints h a w l v := by
  obtain ⟨tree,leaf,_⟩ := d.address l
  funext i
  rw [Plain.ends,Plain.address,tree,leaf]
  rfl

private theorem result (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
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

/-- A successful layer with exact ordinary charges and block count.
The interpreter equality in Run.execute permits any continuation fuel. -/
theorem advance (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (valid : Pass w l (bits h a l p) v) :
    let x := bits h a l p
    ∃ u, Done s u h a w l p v ∧
      Unary.Run h s u (steps l x v) (ordinary l x v) (1 + calls l v) := by
  obtain ⟨t,o,u,d,ready,done,kept,exec⟩ := LayerFields.advance r e.draw e.data.bank h
    (v := v) (by rw [e.query]; exact valid.decoded) valid.small valid.cover
  rw [e.query] at d exec
  rw [ends e.data] at done
  exact ⟨u,result e r valid d ready done kept,(LoadedPath.of_exact exec).2⟩

theorem Done.cost (d : Done s u h a w l p v) :
    let x := bits h a l p
    steps l x v ≤ LayerDraw.rankAllowance l + 142 + Plain.instructions (layer l.val).plain
      (calls l v) ∧ ordinary l x v ≤ budget l (calls l v) := by
  obtain ⟨_,_,dec,_,_⟩ := d.stages
  exact bounds dec

end Alias29.U2752.Verifier.FirstPlain
