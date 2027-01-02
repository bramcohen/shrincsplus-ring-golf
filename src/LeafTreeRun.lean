import LeafTreeTrace
import TreeLeafFixed2752

/-! A single interpreter equality for all 412 HT3 leaves, from the
shared prologue to the return through x1. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat} {seed : BitVec 128}

theorem part (ready : TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    (sk : TreeLeaf.Seed s seed) (h : Hash) : ∃ u t, Part m h seed g s u t := by
  obtain ⟨u, prf, entry, kept⟩ := TreeLeaf.run_group_fixed (prf_at m) ready hg sk h
  obtain ⟨t, leaves, result⟩ := from_prf entry hg h
  exact ⟨u,t,hg,ready,sk,prf,entry,kept,leaves,result⟩

private theorem groups (ready : TreeLeaf.Ready (prologue m) s g)
    (sk : TreeLeaf.Seed s seed) (h : Hash) (n : Nat) (stop : g+n = 34) :
    ∃ t, Runs m h s t (Fold.total (partSteps m) g (n+1))
      (Fold.total (partCycles m) g (n+1)) (Fold.total partBlocks g (n+1)) ∧
      Groups m h seed g s t := by
  induction n generalizing s g with
  | zero =>
    rw [Nat.add_zero] at stop
    subst g
    obtain ⟨_,t,q⟩ := part ready (by decide) sk h
    exact ⟨t,q.trace,.last q⟩
  | succ n ih =>
    have more : g < 34 := by omega
    obtain ⟨_,v,q⟩ := part ready (by omega) sk h
    obtain ⟨r,k⟩ := q.next more
    obtain ⟨t,rest,path⟩ := ih r k (by omega)
    exact ⟨t,join q.trace rest,.next more q path⟩

def treeSteps (m : Mode) := if m = .sign then 31165283 else 29215287
def treeCycles (m : Mode) := if m = .sign then 88986548 else 87035316

theorem tree_prices (m : Mode) :
    7 + Fold.total (partSteps m) 0 35 = treeSteps m ∧
    7 + Fold.total (partCycles m) 0 35 = treeCycles m ∧
    0 + Fold.total partBlocks 0 35 = 380723 := by
  cases m <;> decide +kernel

structure Returned (m : Mode) (h : Hash) (seed : BitVec 128) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  dst : t.getReg .x3 = triples 412
  leaf : t.getReg .x4 = 412
  frame : ∀ p, OutsideGroups m 0 p → t.getMem p = s.getMem p
  trace : ∃ u, Steps m.image s 7 7 u ∧ Groups m h seed 0 u t

/-- The actual leaf subroutine, including all 447 PRF calls, 35
conversions, 412 leaf computations, exports and the final JALR. -/
theorem tree (m : Mode) (pc : s.pc = prologue m) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    ∃ t, Runs m h s t (treeSteps m) (treeCycles m) 380723 ∧ Returned m h seed s t := by
  obtain ⟨u, setup, ready, regs, mem⟩ := TreeLeaf.start (prf_at m) pc index
  have sk : TreeLeaf.Seed u seed := TreeLeaf.Seed.of_words
    (by rw [mem _ (by decide), mem _ (by decide), key])
  obtain ⟨t, run, path⟩ := groups ready sk h 34 rfl
  obtain ⟨link, stack, ret, dst, leaf⟩ := path.control
  obtain ⟨a,b,c⟩ := tree_prices m
  rw [regs .x1 (by decide)] at ret
  refine ⟨t,price_eq (join (steps setup) run) a b c,ret,link.trans (regs _ (by decide)),
    stack.trans (regs _ (by decide)),dst,leaf,?_,u,setup,path⟩
  intro p hp
  exact (path.frame p hp).trans (mem p (by rintro rfl; exact hp.2.2.1 rfl))

theorem Returned.written (q : Returned m h seed s t) (f : Nat) (hf : f < 412) :
    Written m h t (f/12) (f%12) := by
  obtain ⟨_,_,path⟩ := q.trace
  exact path.written _ _ (by omega) (by omega) (by unfold LeafMark.size; omega)

theorem Returned.saved (q : Returned m h seed s t) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 := by
  constructor <;> apply q.frame <;>
    unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop Outside <;>
    exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, fun _ => by decide⟩, by decide⟩,
      by decide, by decide⟩

end Alias29.U2752.LeafAll
