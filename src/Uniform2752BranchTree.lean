import Uniform2752BranchChains
import LeafTreeRun
set_option autoImplicit false
namespace Alias29.U2752.Branch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll (AtChain Entry OutsideLeaf leafRegs leafSteps leafCycles digits
 digit_range afterPC OutsideLeaves ordinarySteps ordinaryCycles extra groupSteps groupCycles
 groupCalls groupRegs CoeffEntry Converted convert prologue prf_at OutsideGroups partSteps
 partCycles partBlocks treeSteps treeCycles tree_prices)
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
variable {m : Mode} {s t : MachineState} {g j : Nat} {seed : BitVec 128}
structure Outcome0 (m : Mode) (s t : MachineState) (g j : Nat) : Prop where
 start : Entry m s g j
 pc : t.pc = nextPC m g j (s.getReg .x1)
 regs : RegsPreserved leafRegs s t
 frame : ∀ p, OutsideLeaf m (12*g+j) p → t.getMem p = s.getMem p
 trace : ∃ u v, Via0 m (12*g+j) (digits g) 0 u v ∧ Dispatched m v t g j
theorem Outcome0.ports (q : Outcome0 m s t g j) : Ports t :=
 ⟨(q.regs _ (by decide)).trans q.start.ports.mode,
   (q.regs _ (by decide)).trans q.start.ports.input,
   (q.regs _ (by decide)).trans q.start.ports.len,
   (q.regs _ (by decide)).trans q.start.ports.output,
   (q.regs _ (by decide)).trans q.start.ports.radix⟩
theorem Outcome0.next_leaf (q : Outcome0 m s t g j) (more : j+1 < LeafMark.size g) :
  Entry m t g (j+1) := by
 obtain ⟨_,_,_,out⟩ := q.trace
 exact ⟨q.pc.trans (if_pos more), q.ports, (q.regs _ (by decide)).trans q.start.top, out.dst,
  out.leaf, (q.regs _ (by decide)).trans q.start.count, out.withinGroup⟩
structure Finished0 (m : Mode) (s t : MachineState) (g j : Nat) : Prop where
 pc : t.pc = afterPC m g (s.getReg .x1)
 dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
 leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
 ports : Ports t
 regs : RegsPreserved leafRegs s t
 frame : ∀ p, OutsideLeaves m g j p → t.getMem p = s.getMem p
structure Group0 (m : Mode) (s t : MachineState) (g : Nat) : Prop where
 pc : t.pc = afterPC m g (s.getReg .x1)
 dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
 leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
 ports : Ports t
 regs : RegsPreserved groupRegs s t
 frame : ∀ p, LeafPoly.OutsideCoeffs p → OutsideLeaves m g 0 p → t.getMem p = s.getMem p
 trace : ∃ u, Converted m s u g ∧ Finished0 m u t g 0
theorem Group0.next (q : Group0 m s t g) (hg : g < 34) :
  t.pc = m.group ∧ t.getReg .x3 = triples (12*(g+1)) ∧
   t.getReg .x4 = BitVec.ofNat 64 (12*(g+1)) := by
 rw [q.pc, afterPC, if_pos hg, q.dst, q.leaf, full_size hg, Nat.mul_succ]
 exact ⟨rfl,rfl,rfl⟩
theorem Group0.ret (q : Group0 m s t 34) :
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 :=
 ⟨q.pc,q.dst,q.leaf⟩
private theorem frame_low (q : Group0 m s t g) (a : Word)
  (ha : a.toNat < 0x2000 ∨ a.toNat = 0x2008) : t.getMem a = s.getMem a := by
 apply q.frame
 · unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
   exact ⟨by omega, by omega⟩
 · unfold OutsideLeaves LeafAll.OutsideLoop LeafMark.Outside
   exact ⟨⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
theorem Group0.tree (q : Group0 m s t g) : t.getMem 0x2008 = s.getMem 0x2008 :=
 frame_low q _ (by decide)
theorem Group0.keep_seed (q : Group0 m s t g) (sk : TreeLeaf.Seed s seed) :
  TreeLeaf.Seed t seed :=
 ⟨(frame_low q _ (by decide)).trans sk.lo, (frame_low q _ (by decide)).trans sk.hi⟩
theorem Group0.ready {answers : List (BitVec 256)} (q : Group0 m s t g)
  (entry : TreeLeaf.Coefficients (prologue m) s g answers) (hg : g < 34) :
  TreeLeaf.Ready (prologue m) t (g+1) := by
 obtain ⟨pc, dst, leaf⟩ := q.next hg
 have groupPC : m.group = prologue m + 28 := by cases m <;> rfl
 exact ⟨pc.trans groupPC, dst, leaf, q.ports.mode, q.ports.input, q.ports.len,
  q.ports.radix, q.tree.trans entry.tree⟩
structure Part0 (m : Mode) (seed : BitVec 128) (g : Nat) (s u t : MachineState) : Prop where
 bound : g < 35
 ready : TreeLeaf.Ready (prologue m) s g
 key : TreeLeaf.Seed s seed
 entry : ∃ answers, TreeLeaf.Coefficients (prologue m) u g answers
 kept : TreeLeaf.Preserved s u g
 result : Group0 m u t g
variable {u : MachineState}
theorem Part0.next (q : Part0 m seed g s u t) (next : g < 34) :
  TreeLeaf.Ready (prologue m) t (g+1) ∧ TreeLeaf.Seed t seed := by
 have low : u.getMem 16 = s.getMem 16 := q.kept.frame _ (by decide) (Or.inl (by decide))
 have high : u.getMem 24 = s.getMem 24 := q.kept.frame _ (by decide) (Or.inl (by decide))
 obtain ⟨_, entry⟩ := q.entry
 exact ⟨q.result.ready entry next, q.result.keep_seed ⟨low.trans q.key.lo, high.trans q.key.hi⟩⟩
theorem Part0.frame (q : Part0 m seed g s u t) (p : Word) (hp : OutsideGroups m g p) :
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
theorem Part0.control (q : Part0 m seed g s u t) :
  t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 :=
 ⟨(q.result.regs _ (by decide)).trans q.kept.link,
  (q.result.regs _ (by decide)).trans q.kept.stack⟩
inductive Groups0 (m : Mode) (seed : BitVec 128) : Nat → MachineState → MachineState → Prop
 | last {s u t : MachineState} (q : Part0 m seed 34 s u t) : Groups0 m seed 34 s t
 | next {g : Nat} {s u v t : MachineState} (hg : g < 34) (q : Part0 m seed g s u v)
    (rest : Groups0 m seed (g+1) v t) : Groups0 m seed g s t
theorem Groups0.frame (path : Groups0 m seed g s t) (p : Word) (hp : OutsideGroups m g p) :
  t.getMem p = s.getMem p := by
 induction path with
 | last q => exact q.frame p hp
 | next _ q _ ih =>
   have frame := hp.2.2.2
   exact (ih ⟨hp.1,hp.2.1,hp.2.2.1,by omega⟩).trans (q.frame p hp)
theorem Groups0.control (path : Groups0 m seed g s t) :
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
structure Returned0 (m : Mode) (s t : MachineState) : Prop where
 pc : t.pc = s.getReg .x1 &&& ~~~1#64
 link : t.getReg .x1 = s.getReg .x1
 stack : t.getReg .x2 = s.getReg .x2
 dst : t.getReg .x3 = triples 412
 leaf : t.getReg .x4 = 412
 frame : ∀ p, OutsideGroups m 0 p → t.getMem p = s.getMem p
end Alias29.U2752.Branch
