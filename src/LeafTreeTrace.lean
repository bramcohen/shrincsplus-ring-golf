import LeafGroupFrame

/-! Traces of the HT3 group loop from an arbitrary group to the final
return. The output region shrinks monotonically as groups finish. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s u t : MachineState} {h : Hash} {g : Nat} {seed : BitVec 128}

def OutsideGroups (m : Mode) (g : Nat) (p : Word) :=
  LeafPoly.OutsideCoeffs p ∧ OutsideLoop m p ∧ p.toNat ≠ 0x2008 ∧
    (p.toNat < 0x80000 + 72*(12*g) ∨ 0x80000 + 72*412 ≤ p.toNat)

def partSteps (m : Mode) (g : Nat) := (TreeLeaf.groupCost g).steps + groupSteps m g
def partCycles (m : Mode) (g : Nat) := (TreeLeaf.groupCost g).cycles + groupCycles m g
def partBlocks (g : Nat) := (TreeLeaf.groupCost g).blocks + groupCalls g

structure Part (m : Mode) (h : Hash) (seed : BitVec 128) (g : Nat)
    (s u t : MachineState) : Prop where
  bound : g < 35
  ready : TreeLeaf.Ready (prologue m) s g
  key : TreeLeaf.Seed s seed
  prf : Runs m h s u (TreeLeaf.groupCost g).steps (TreeLeaf.groupCost g).cycles
    (TreeLeaf.groupCost g).blocks
  entry : TreeLeaf.Coefficients (prologue m) u g (evalWithAnswerFn h (TreeLeaf.queries seed g))
  kept : TreeLeaf.Preserved s u g
  leaves : Runs m h u t (groupSteps m g) (groupCycles m g) (groupCalls g)
  result : Group m h u t g

theorem Part.trace (q : Part m h seed g s u t) :
    Runs m h s t (partSteps m g) (partCycles m g) (partBlocks g) := join q.prf q.leaves

theorem Part.next (q : Part m h seed g s u t) (next : g < 34) :
    TreeLeaf.Ready (prologue m) t (g+1) ∧ TreeLeaf.Seed t seed := by
  have low : u.getMem 16 = s.getMem 16 := q.kept.frame _ (by decide) (Or.inl (by decide))
  have high : u.getMem 24 = s.getMem 24 := q.kept.frame _ (by decide) (Or.inl (by decide))
  exact ⟨q.result.ready q.entry next, q.result.keep_seed ⟨low.trans q.key.lo, high.trans q.key.hi⟩⟩

theorem Part.frame (q : Part m h seed g s u t) (p : Word) (hp : OutsideGroups m g p) :
    t.getMem p = s.getMem p := by
  have hg := q.bound
  have limit : 12*g + LeafMark.size g ≤ 412 := by unfold LeafMark.size; omega
  have frame := hp.2.2.2
  have data := hp.2.1.1.1
  have neq := hp.2.2.1
  have buf := hp.1.1
  unfold LeafPoly.OutsideAnswers at buf
  have len : TreeLeaf.calls g ≤ 13 := by unfold TreeLeaf.calls TreeLeaf.size; omega
  exact (q.result.frame p hp.1 ⟨hp.2.1, by omega⟩).trans (q.kept.frame p (by omega) (by omega))

theorem Part.control (q : Part m h seed g s u t) :
    t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 :=
  ⟨(q.result.regs _ (by decide)).trans q.kept.link,
   (q.result.regs _ (by decide)).trans q.kept.stack⟩

inductive Groups (m : Mode) (h : Hash) (seed : BitVec 128) :
    Nat → MachineState → MachineState → Prop
  | last {s u t : MachineState} (q : Part m h seed 34 s u t) : Groups m h seed 34 s t
  | next {g : Nat} {s u v t : MachineState} (hg : g < 34) (q : Part m h seed g s u v)
      (rest : Groups m h seed (g+1) v t) : Groups m h seed g s t

theorem Groups.frame (path : Groups m h seed g s t) (p : Word) (hp : OutsideGroups m g p) :
    t.getMem p = s.getMem p := by
  induction path with
  | last q => exact q.frame p hp
  | next _ q _ ih =>
    have frame := hp.2.2.2
    exact (ih ⟨hp.1,hp.2.1,hp.2.2.1,by omega⟩).trans (q.frame p hp)

theorem Groups.control (path : Groups m h seed g s t) :
    t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 := by
  induction path with
  | last q =>
    obtain ⟨pc, dst, leaf⟩ := q.result.ret
    rw [q.kept.link] at pc
    exact ⟨q.control.1,q.control.2,pc,dst,leaf⟩
  | next _ q _ ih =>
    obtain ⟨link, stack, pc, dst, leaf⟩ := ih
    rw [q.control.1] at pc
    exact ⟨link.trans q.control.1, stack.trans q.control.2, pc, dst, leaf⟩

private theorem prior (m : Mode) {f : Nat} (hf : f < 412) (before : f < 12*g)
    (i : Nat) (hi : i < 9) :
    OutsideGroups m g (triples f + BitVec.ofNat 64 (8*i)) := by
  unfold OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop Outside
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩,
    by omega, by omega⟩

theorem Groups.written (path : Groups m h seed g s t) (l j : Nat)
    (lo : g ≤ l) (bound : l < 35) (hj : j < LeafMark.size l) : Written m h t l j := by
  induction path with
  | last q =>
    have same : l = 34 := by omega
    subst l
    exact q.result.exports j hj
  | @next g s u v t hg q rest ih =>
    rcases Nat.eq_or_lt_of_le lo with rfl | later
    · obtain ⟨a,b,done,words⟩ := q.result.exports j hj
      refine ⟨a,b,done,fun i hi => ?_⟩
      unfold LeafMark.size at hj
      exact (rest.frame _ (prior m (by omega) (by omega) i hi)).trans (words i hi)
    · exact ih later

end Alias29.U2752.LeafAll
