import VerifierAbsorbFrame

/-! Obtain all nine suffix marks from the unpacked field records.
The last HT3 mark has a different split and the same numeric bound. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def Fields (s : MachineState) (l : Fin 4) :=
  ∀ i : Fin 9, Plain.field s l (index l i.val) < 131 * 2^121

theorem shape : ∀ (l : Fin 4) (i : Fin 9),
    let descriptor := fixed (Plain.first l + index l i.val)
    descriptor.getD 0 0 * 2^(descriptor.getD 2 0) = 131 * 2^121 := by decide +kernel

variable {s t o u z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {ys : Ends} {x : BitVec 144}

theorem fields (bounds : Fields s l)
    (same : ∀ p : Word, 8192 ≤ p.toNat → p.toNat < 13824 → z.getMem p = s.getMem p) :
    Marks s z l := by
  intro i
  have keep (d : Nat) (hd : d ∈ [0,8,16]) :=
    same (markPtr l i + BitVec.ofNat 64 d) (markRange l i d hd).1 (markRange l i d hd).2
  have low := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at low
  have mid : z.getMem (markPtr l i + 8) = s.getMem (markPtr l i + 8) := keep 8 (by decide)
  have top : z.getMem (markPtr l i + 16) = s.getMem (markPtr l i + 16) := keep 16 (by decide)
  have small : Plain.field s l (index l i.val) < 2^129 := (bounds i).trans (by decide)
  have val : (markNode s l i).toNat = Plain.field s l (index l i.val) := by
    rw [markNode,Plain.marks,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change (markNode s l i).toNat = Combine.limbs (s.getMem (markPtr l i))
    (s.getMem (markPtr l i + 8)) (s.getMem (markPtr l i + 16)) at val
  dsimp only
  rw [low,mid,top]
  have := (markNode s l i).isLt
  unfold Combine.limbs at val
  exact ⟨by omega,by omega⟩

/-- Start at the end of the first pair writer, including the limit
increment. The earlier execution leaves all mark limbs unchanged. -/
theorem enter (d : LayerDraw.Decoded s t l x v) (r : LayerCheck.Ready s t o l v)
    (p : Plain.Done s o u l ys) (a : Pairs.Ready s u z l v ys)
    (bound : (LayerDraw.leaf s l).toNat < 4096) (tab : Selectors s) (marks : Fields s l) :
    Live s z l v .first 0 ys := by
  have keep (q : Word) (lo : 8192 ≤ q.toNat) (hi : q.toNat < 13824) :
      z.getMem q = s.getMem q := by
    have size := (Plain.size l).2
    rw [a.mem q (Pairs.outside q (.inl hi) l),p.mem q (by omega) (by omega),
      r.mem q (by intro e; rw [e] at lo; contradiction)
        (by intro e; rw [e] at lo; contradiction),
      d.outside q (by omega) (by intro e; rw [e] at lo; contradiction)
        (.inl (by unfold RankFront.output; omega))]
  refine ⟨⟨a.layerWord,a.ptr,a.leaf,a.tree,bound,a.data,
    a.selectors (Pairs.throughPlain d r p tab),r.valid,fields marks keep,
    fun i => a.word (Fin.natAdd (layer l.val).plain i)⟩,a.pc,a.index,a.limit,
    a.cursor.toPtr,a.cursor.fromPtr,?_,a.bank,a.mask,a.pairs⟩
  rw [a.selectorPtr,sel,show BitVec.ofNat 64 (8*0) = 0#64 by rfl,BitVec.add_zero]

end Alias29.U2752.Verifier.Absorb
