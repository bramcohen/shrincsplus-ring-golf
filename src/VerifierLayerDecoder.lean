import VerifierLayerDraw2752
import SplitDecoderDraw

/-! Place the split decoder in the actual verifier layer loop. From the
accepted quotient branch use its rank limbs and preserved tables, then
recover the draw entry from the output words and the still-live x29. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row rank
open RankFront (output)
open SuffixBank (first second)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem decoderAt : CodeAt image 8420 SplitDecoder.code := partAt 61 73 (by decide)

variable {s t u : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

/-- State supplied to the sibling check, measured from the original
draw input. The only new write window is the 21 or 22 decoded words. -/
structure Decoded (s u : MachineState) (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) : Prop where
  pc : u.pc = 8712
  index : u.getReg .x23 = BitVec.ofNat 64 l.val
  ptr : u.getReg .x4 = row l
  leaf : u.getReg .x26 = LayerDraw.leaf s l
  tree : u.getReg .x27 = LayerDraw.tree s l
  saved : u.getMem 4400 = s.getReg .x24
  quotient : (u.getReg .x29).toNat = x.toNat / newNX l.val
  accepted : Draw.decode l.val x = some v
  observed : SplitDecoder.observe l u = some v
  data : Rows u
  tables : RankFront.Loaded u
  outside : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → q ≠ 4400 →
    q.toNat < output ∨ output + 8*((layer l.val).plain + 9) ≤ q.toNat →
    u.getMem q = s.getMem q
  price : SplitDecoder.cycles l (RankFront.rank l x) ≤ SplitDecoder.allowance l

private theorem finish (g : Gate s t l x) (d : Rows s) (h : RankFront.Loaded s)
    (ok : Draw.decode l.val x = some v) (out : SplitDecoder.Done t u l (RankFront.rank l x)) :
    Decoded s u l x v := by
  have pc := g.accept (by rw [ok]; simp)
  have len : first l + second l = (layer l.val).plain + 9 := by unfold first second; omega
  refine ⟨?_,(out.regs .x23 (by decide)).trans g.index,
    (out.regs .x4 (by decide)).trans g.ptr, (out.regs .x26 (by decide)).trans g.leaf,
    (out.regs .x27 (by decide)).trans g.tree,
    (out.frame 4400 (.inl (by decide))).trans g.saved, ?_, ok,
    (out.observe_eq g.quotient).trans ok, ?_, out.keep (g.tables h), ?_, out.price⟩
  · rw [out.pc,pc]; rfl
  · rw [out.regs .x29 (by decide),g.quotient]
  · apply (g.rows d).keep
    intro q lo _
    have small : ∀ i : Fin 4, output + 8*(first i + second i) ≤ rows := by decide +kernel
    exact out.frame q (.inr ((small l).trans lo))
  · intro q outside ne window
    rw [← len] at window
    exact (out.frame q window).trans (g.outside q outside ne)

/-- No separate rank, remainder, PC or locator assumptions. The gate
already supplies the two registers needed by the checked decoder. -/
theorem Gate.split (g : Gate s t l x) (d : Rows s) (h : RankFront.Loaded s)
    (ok : Draw.decode l.val x = some v) :
    ∃ u, Steps image t (SplitDecoder.instructions l (RankFront.rank l x))
      (SplitDecoder.cycles l (RankFront.rank l x)) u ∧
      Decoded s u l x v ∧ RegsPreserved SplitDecoder.clobber t u := by
  have codeAt : CodeAt image t.pc SplitDecoder.code := by
    rw [g.accept (by rw [ok]; simp)]
    exact decoderAt
  obtain ⟨eq,valid,lower,upper⟩ := g.rank
  have rank : BitVec.ofNat 112 (x.toNat % newNX l.val) = RankFront.rank l x :=
    BitVec.eq_of_toNat_eq (eq.trans (RankFront.rank_eq l x).1.symm)
  rw [rank] at valid lower upper
  obtain ⟨u,st,out⟩ := SplitDecoder.run codeAt (g.tables h) g.index valid lower upper
  exact ⟨u,st,finish g d h ok out,out.regs⟩

end Alias29.U2752.Verifier.LayerDraw
