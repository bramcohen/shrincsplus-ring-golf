import VerifierPairWriter
import VerifierPairSelectors

/-! First absorbing tier. The verifier raises the limit by four
and enters the body with x25 still pointing at the first new digit.
x1 retains the layer even though the writer used x23 as a scratch. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite
open LayerDraw (partAt row)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open Alias29.Images.Startup (nodeLo0 nodeLo1)

def clobber := .x3 :: scratch

structure Ready (s u z : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (ys : Ends) : Prop where
  pc : z.pc = 9656
  bank : Bank z (LayerDraw.tree s l).toNat ys (layer l.val).plain
  pairs : Prefix z (LayerDraw.tree s l).toNat ys l 0
  cursor : Cursor z (layer l.val).plain (layer l.val).pairs
  mask : (z.getReg .x24).toNat < 2^(layer l.val).plain
  index : z.getReg .x25 = BitVec.ofNat 64 (layer l.val).plain
  limit : z.getReg .x3 = BitVec.ofNat 64 ((layer l.val).plain + 4)
  layerWord : z.getReg .x1 = BitVec.ofNat 64 l.val
  ptr : z.getReg .x4 = row l
  selectorPtr : z.getReg .x9 = row l + 192
  leaf : z.getReg .x26 = LayerDraw.leaf s l
  tree : z.getReg .x27 = LayerDraw.tree s l
  saved : z.getMem 4400 = s.getReg .x24
  lo : z.getMem 4416 = nodeLo0 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
  hi : z.getMem 4424 = nodeLo1 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
  word : ∀ i : Fin ((layer l.val).plain + 9),
    z.getMem (BitVec.ofNat 64 (RankFront.output + 8*i.val)) = BitVec.ofNat 64 (v.word i)
  data : LayerDraw.Rows z
  tables : RankFront.Loaded z
  regs : RegsPreserved clobber u z
  mem : ∀ w, (∀ p < (layer l.val).pairs, ∀ off ∈ PairWrite.fixed, w ≠ dst p off) →
    z.getMem w = u.getMem w

variable {s t o u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {ys : Ends}

theorem outside (p : Word) (hp : p.toNat < 13824 ∨ 14328 ≤ p.toNat) (l : Fin 4) :
    ∀ j < (layer l.val).pairs, ∀ off ∈ PairWrite.fixed, p ≠ dst j off := by
  intro j hj off ho
  have cap : (layer l.val).pairs ≤ 7 := by rcases shape l with ⟨_,h,_⟩|⟨_,h,_⟩ <;> omega
  have small : off ≤ 64 := by simp [PairWrite.fixed] at ho; omega
  rw [Ne,← BitVec.toNat_inj,dst,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Ready.selectors (a : Ready s u z l v ys) (h : Selectors u) : Selectors z := by
  apply h.keep
  intro p lo _ _
  exact a.mem p (outside p (by omega) l)

theorem Ready.selector (a : Ready s u z l v ys) (i : Fin 9) :
    let p := z.getReg .x9 + BitVec.ofNat 64 (8*i.val)
    accessValid p 8 = true ∧ z.getMem p = PairSelector.Half.rowAddress selectorBase l i :=
  Pairs.selector a.data a.selectorPtr i

theorem Ready.padded (a : Ready s u z l v ys) (odd : oddRow l = true) :
    Stored z 6 (LayerDraw.tree s l).toNat (ys 12) 0 := (odd_boundary a.pairs odd).1

theorem run (r : LayerCheck.Ready s t o l v) (a : Plain.Done s o u l ys) :
    ∃ z, Steps image u (cost l + 1) (cost l + 1) z ∧ Ready s u z l v ys := by
  obtain ⟨w,first,b⟩ := write a.pc a.bank a.count
  have next := symRun_sound raiseLimit (partAt 369 1 (by decide)) w b.pc trivial
  let z := raiseLimit.res.toState w
  have keep : RegsPreserved [.x3] w z :=
    SymState.regsPreserved (st := raiseLimit.res.st) (by decide) w _
  have regs : RegsPreserved clobber u z := b.regs.trans keep (by decide) (by decide)
  have read (p : Word) (hp : p.toNat < 13824 ∨ 14328 ≤ p.toNat) :
      z.getMem p = u.getMem p := b.mem p (outside p hp l)
  have bank := b.bank
  have cur := b.cursor
  refine ⟨z,first.trans next,⟨rfl,⟨bank.treeWord,bank.lo,bank.mid,bank.bit⟩,
    fun j hj d hd => b.pairs j hj d hd,⟨cur.fromPtr,cur.toPtr,cur.mask⟩,?_,
    (regs .x25 (by decide)).trans a.index,?_,(regs .x1 (by decide)).trans a.saved,
    (regs .x4 (by decide)).trans ((a.regs .x4 (by decide)).trans r.ptr),
    (regs .x9 (by decide)).trans a.cursor,
    (regs .x26 (by decide)).trans ((a.regs .x26 (by decide)).trans r.leaf),
    (regs .x27 (by decide)).trans ((a.regs .x27 (by decide)).trans r.tree),
    (read 4400 (by decide)).trans ((a.mem 4400 (by decide) (.inl (by decide))).trans r.saved),
    (read 4416 (by decide)).trans ((a.mem 4416 (by decide) (.inl (by decide))).trans r.lo),
    (read 4424 (by decide)).trans ((a.mem 4424 (by decide) (.inl (by decide))).trans r.hi),
    ?_,?_,?_,regs,fun p hp => b.mem p hp⟩⟩
  · rw [regs .x24 (by decide)]; exact a.mask
  · change w.getReg .x3 + 4#64 = _
    rw [b.regs .x3 (by decide),a.count,BitVec.ofNat_add]
  · intro i
    have cap := (Plain.size l).2
    have lo : 16384 ≤ (BitVec.ofNat 64 (RankFront.output + 8*i.val)).toNat := by
      unfold RankFront.output
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (read _ (by omega)).trans ((a.mem _ (by omega) (by omega)).trans (r.word i))
  · apply a.data.keep
    intro p lo _
    unfold rows base at lo
    exact read p (by omega)
  · apply a.tables.keep
    intro p lo _
    unfold RankFront.start at lo
    exact read p (by omega)

end Alias29.U2752.Verifier.Pairs
