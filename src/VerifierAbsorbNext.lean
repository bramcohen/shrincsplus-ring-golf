import VerifierAbsorbTier
import VerifierPairLater

/-! Execute the two intervening pair writers and the limit
increments. The new bank is unchanged while the pair prefix grows. -/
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

open Pairs (Later)
open LayerDraw (part partAt)

def prevTier : Later → Tier | .afterFour => .first | .afterSix => .middle
def nextTier : Later → Tier | .afterFour => .middle | .afterSix => .last

abbrev middle.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 2#64)) }, [], []⟩, (.c 0x276c#64), .fuel, 1, 1⟩
theorem middle : (symRun {} (part 478 1) 10088 1) = some middle.res := by rfl
abbrev last.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 3#64)) }, [], []⟩, (.c 0x28e4#64), .fuel, 1, 1⟩
theorem last : (symRun {} (part 572 1) 10464 1) = some last.res := by rfl

variable {s u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {ys : Ends}

private theorem raise (g : Later) (pc : w.pc = g.stop)
    (old : w.getReg .x3 = BitVec.ofNat 64 (index l (prevTier g).stop)) :
    ∃ z, Steps image w 1 1 z ∧ z.pc = (nextTier g).pc ∧
      z.getReg .x3 = BitVec.ofNat 64 (index l (nextTier g).stop) ∧
      RegsPreserved [.x3] w z ∧ ∀ p, z.getMem p = w.getMem p := by
  cases g with
  | afterFour =>
    refine ⟨_,symRun_sound middle (partAt 478 1 (by decide)) w pc trivial,rfl,?_,
      SymState.regsPreserved (st := middle.res.st) (by decide) w _,fun _ => rfl⟩
    change w.getReg .x3 + 2#64 = _
    rw [old,bv_ofNat_add]
    rfl
  | afterSix =>
    refine ⟨_,symRun_sound last (partAt 572 1 (by decide)) w pc trivial,rfl,?_,
      SymState.regsPreserved (st := last.res.st) (by decide) w _,fun _ => rfl⟩
    change w.getReg .x3 + 3#64 = _
    rw [old,bv_ofNat_add]
    rfl

theorem extend (g : Later) (a : Live s u l v (prevTier g) (prevTier g).stop ys) :
    ∃ z, Steps image u (g.fee+1) (g.fee+1) z ∧
      Live s z l v (nextTier g) (nextTier g).head.val ys ∧
      ∀ p : Word, p.toNat < 13824 ∨ 14544 ≤ p.toNat → z.getMem p = u.getMem p := by
  have prev : g.prev = (prevTier g).head := by cases g <;> rfl
  have dest : g.dest = (nextTier g).head := by cases g <;> rfl
  have pos : (prevTier g).stop = (nextTier g).head.val := by cases g <;> rfl
  have len : PairWrite.need l g.dest = index l (prevTier g).stop := by
    rw [dest,Tier.need,pos]
  have pc : u.pc = g.pc := by
    rw [a.pc,if_neg (lt_irrefl _)]
    cases g <;> rfl
  obtain ⟨w,go,endPc,bank,pairs,cur,keep,frame⟩ := g.run (l := l) (ys := ys)
    (tree := (LayerDraw.tree s l).toNat) pc (by rw [len]; exact a.limit)
    (by rw [len]; exact a.bank) (by rw [prev]; exact a.pairs)
    (by rw [prev]; exact a.endpointPtr) (by rw [prev]; exact a.slotPtr)
  obtain ⟨z,inc,entry,bound,regs,same⟩ := raise g endPc ((keep .x3 (by decide)).trans a.limit)
  have mem (p : Word) (hp : p.toNat < 13824 ∨ 14544 ≤ p.toNat) : z.getMem p = u.getMem p := by
    apply (same p).trans
    apply frame
    intro j _ hj off ho
    have small := hj.trans_le (PairWrite.active l g.dest).1
    have cap : off ≤ 64 := by simp [PairWrite.fixed] at ho; omega
    rw [Ne,← BitVec.toNat_inj,dst,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have total : RegsPreserved Pairs.clobber u z := keep.trans regs (by decide) (by decide)
  have stable := a.toControl.keep (fun p _ h => mem p h) (by
    intro r h
    apply total
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> decide)
  rw [dest] at bank pairs cur
  rw [Tier.need] at bank
  refine ⟨z,go.trans inc,⟨stable,entry.trans (if_pos (nextTier g).bounds.1).symm,?_,bound,
    (regs .x21 (by decide)).trans cur.toPtr,(regs .x20 (by decide)).trans cur.fromPtr,?_,
    ⟨(regs .x14 (by decide)).trans bank.treeWord,fun j hj => (same _).trans (bank.lo j hj),
      fun j hj => (same _).trans (bank.mid j hj),fun j hj => ?_⟩,?_,
    fun j hj d hd => (same _).trans (pairs j hj d hd)⟩,mem⟩
  · rw [total .x25 (by decide),a.pos,pos]
  · rw [total .x9 (by decide),a.selector,pos]
  · rw [regs .x24 (by decide)]; exact bank.bit j hj
  · rw [total .x24 (by decide),← pos]; exact a.mask

#print axioms extend
end Alias29.U2752.Verifier.Absorb
