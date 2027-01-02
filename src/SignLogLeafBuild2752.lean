import SignLogLeafSteps2752
import LowerLeafBridge
import Uniform2752TracePrefix

/-! Run all three lower leaf builders on the failure-log image. The trace
keeps the live HASH queries in order, one block each, separately from the
ordinary cycles. It also records the exact instruction count for execution. -/

namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerLeaf (base groups Ready Group Exact)
open LowerLeaf.All (blocks Fixed Stored)
open SignLoop.Counter (TPrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

inductive Trace (h : Hash) :
    MachineState → MachineState → List Query → ℕ → ℕ → Prop where
  | steps {s t k c} (run : Steps image s k c t) : Trace h s t [] k c
  | hash {q s} (op : Issued.QueryAt image q s) (one : q.blocks = 1) :
      Trace h s (writeHash s (h q)) [q] 1 0
  | trans {s t u tr xs k o j c} (first : Trace h s t tr k o) (next : Trace h t u xs j c) :
      Trace h s u (tr ++ xs) (k+j) (o+c)

variable {l : Layer} {s t : MachineState} {h : Hash} {k c b o : ℕ} {tr : List Query}

theorem Trace.runs (run : Trace h s t tr k o) :
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (o + 130 * tr.length) tr.length := by
  induction run with
  | steps st =>
    intro fuel
    rw [st.execute, evalWithAnswerFn_map]
    rfl
  | @hash q s op one =>
    intro fuel
    have e := op.input
    subst q
    rw [execute_hash fuel op.op op.mode op.valid, evalWithAnswerFn_bind, evalWithAnswerFn_map, one]
    rfl
  | @trans s t u tr xs k o j c _ _ first next =>
    intro fuel
    rw [Nat.add_comm k j, ← Nat.add_assoc, first, next, charge_charge, List.length_append,
      show o + 130 * tr.length + (c + 130 * xs.length) = o+c + 130 * (tr.length+xs.length) by omega]

theorem Trace.prepend {post : MachineState → Prop} {xs : List Query}
    (run : Trace h s t tr k o) (next : TPrefix image h post t xs b c) :
    TPrefix image h post s (tr ++ xs) (tr.length + b) (o+c) := by
  induction run generalizing xs b c with
  | steps st => simpa using TPrefix.steps st next
  | hash op one => simpa only [List.singleton_append, List.length_singleton, one, Nat.zero_add]
      using TPrefix.hash op next
  | trans _ _ first last =>
    rw [List.append_assoc, List.length_append, Nat.add_assoc, Nat.add_assoc]
    exact first (last next)

theorem Trace.prefix (run : Trace h s t tr k o) : TPrefix image h (Eq t) s tr tr.length o := by
  simpa using run.prepend (TPrefix.next (post := Eq t) rfl)

/-- Reuse the same endpoint in a paid continuation. HASH blocks and ordinary
cycles are separate arguments of `FixedSegment`. -/
theorem Trace.fixed (run : Trace h s t tr k o) : FixedSegment image h (Eq t) s tr.length o := by
  induction run with
  | steps st => exact .steps st (.next rfl)
  | @hash q s op one =>
    have e := op.input
    subst q
    rw [List.length_singleton, ← one]
    exact .hash op.op op.mode op.valid (.next rfl)
  | trans _ _ x y =>
    rw [List.length_append]
    exact x.bind (by rintro _ rfl; exact y)

theorem Trace.one (run : Trace h s t tr k o) : ∀ q ∈ tr, q.blocks = 1 := by
  induction run with
  | steps => simp
  | hash _ one => simpa using one
  | trans _ _ x y =>
    intro q hq
    exact (List.mem_append.mp hq).elim (x q) (y q)

theorem Invariant.trace (inv : Invariant l s) (r : Word) (run : Exact h s t k c b) :
    Invariant l t ∧ ∃ tr o, Trace h (relink r s) (relink r t) tr k o ∧
      tr.length = b ∧ c = o + 130*b := by
  induction run with
  | steps st =>
    obtain ⟨next,part⟩ := inv.steps r st
    exact ⟨next,_,_,.steps part,rfl,rfl⟩
  | @hash s op mode valid one =>
    obtain ⟨next,ask,eq⟩ := inv.hash r (h (hashInput s)) op mode valid
    rw [← eq]
    exact ⟨next,_,_,.hash ask one,rfl,rfl⟩
  | trans _ _ first last =>
    obtain ⟨mid,_,_,x,a,j⟩ := first inv
    obtain ⟨next,_,_,y,b,k⟩ := last mid
    exact ⟨next,_,_,x.trans y,by rw [List.length_append, a, b],by omega⟩

def Segment (h : Hash) (s t : MachineState) : Prop := ∃ tr k o, Trace h s t tr k o

private theorem part (inv : Invariant l s) (r : Word) (seg : LowerLeaf.All.Segment h s t) :
    Invariant l t ∧ Segment h (relink r s) (relink r t) := by
  obtain ⟨_,_,_,run⟩ := seg
  obtain ⟨endAt,_,_,trace,-,-⟩ := inv.trace r run
  exact ⟨endAt,_,_,_,trace⟩

/-- The installed group witnesses use the zero link. Their actual counterparts
are the relinked states, with the same memory, inputs and outputs. -/
structure Built (l : Layer) (h : Hash) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  fixed : Fixed s t
  origin : ∃ v, LowerLeaf.All.Built l h (s.setReg .x1 0) v ∧ t = relink (s.getReg .x1) v
  cuts : ∀ g, g < groups l → ∃ a b,
    Ready l a g (s.getReg .x11) ∧ Group l h a b g (s.getReg .x11) ∧
    Segment h s (relink (s.getReg .x1) a) ∧
    Segment h (relink (s.getReg .x1) a) (relink (s.getReg .x1) b) ∧
    Segment h (relink (s.getReg .x1) b) t ∧ Fixed s a ∧ Stored l g b t

/-- The entry PC and stack pointer suffice. The installed run can use any
return link, so use zero and then relink its steps and group cuts. -/
theorem build_exact (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t tr k o, Trace h s t tr k o ∧ tr.length = blocks l ∧
      o + 130 * tr.length ≤ LowerLeaf.All.cycleBound l ∧ Built l h s t ∧
      ∃ v c, Exact h (s.setReg .x1 0) v k c (blocks l) ∧
        relink (s.getReg .x1) (s.setReg .x1 0) = s ∧ t = relink (s.getReg .x1) v := by
  let a := s.setReg .x1 0
  let r := s.getReg .x1
  have here : Inside l a := .inl (by change body l s.pc = true; rw [pc]; cases l <;> decide)
  have inv : Invariant l a := ⟨rfl,.inr here⟩
  have start : relink r a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨t,k,c,run,price,out⟩ := LowerLeaf.All.build (s := a) h pc sp
  obtain ⟨_,tr,o,trace,len,charge⟩ := inv.trace r run
  rw [start] at trace
  refine ⟨_,_,_,_,trace,len,by omega,
    ⟨?_,rfl,out.stack,out.fixed,⟨t,out,rfl⟩,?_⟩,t,c,run,start,rfl⟩
  · have stop : t.pc = 0 := by rw [out.pc, inv.1]; decide
    change (if t.pc = 0 then r &&& ~~~1#64 else t.pc) = _
    rw [if_pos stop]
  · intro g hg
    obtain ⟨v,w,ready,group,x,y,z,keep,stored⟩ := out.cuts g hg
    obtain ⟨iv,first⟩ := part inv r x
    obtain ⟨iw,middle⟩ := part iv r y
    rw [start] at first
    exact ⟨v,w,ready,group,first,middle,(part iw r z).2,keep,stored.values,stored.marks⟩

theorem build (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t tr k o, Trace h s t tr k o ∧ tr.length = blocks l ∧
      o + 130 * tr.length ≤ LowerLeaf.All.cycleBound l ∧ Built l h s t := by
  obtain ⟨t,tr,k,o,trace,len,cost,out,_⟩ := build_exact h pc sp
  exact ⟨t,tr,k,o,trace,len,cost,out⟩

#print axioms Trace.runs
#print axioms Trace.prefix
#print axioms Trace.fixed
#print axioms Trace.one
#print axioms Invariant.trace
#print axioms build_exact
#print axioms build
end Alias29.U2752.SignerLog.Leaf
