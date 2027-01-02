import ReaderPassingDigit2752

/-! One plain column, then all columns in ascending order. See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends Node src)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
variable {s t o u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {xs ys : Ends} {i : Nat} {h : Hash}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList)

def columnCalls (h : Hash) (l : Fin 4) (v : Draw.Entry l.val)
    (addr : Nat → ChainDigit.Address) (xs : Ends) : Nat → List Query
  | 0 => []
  | i+1 => columnCalls h l v addr xs i ++ queryList h
      (ChainDigit.ideal (addr i) (start l v i) (digit l v i) (xs i))

theorem turn_calls (d : Input s t o l v xs) (a : Live o u l (ends h s l v xs) i)
    (hi : i < (layer l.val).plain) :
    ∃ z, Live o z l (ends h s l v xs) (i+1) ∧ PrefixCalls h image u z
      (queryList h (ChainDigit.ideal (address s l i) (start l v i) (digit l v i) (xs i))) := by
  obtain ⟨first,pc,args,regs,tree,mem⟩ := mark d a hi
  obtain ⟨w,out,run⟩ := ChainDigit.Inline.run_calls chainAt pc args (endpoint d hi).2 h
  have r : Returned u w (ends h s l v xs i) :=
    ⟨out.toValue,out.pc,(out.regs .x14 (by decide)).trans tree,
      regs.trans out.regs (fun _ hf => hf) (by decide),
      fun p hp => (out.mem p hp).trans (mem p)⟩
  have ix := (r.regs .x25 (by decide)).trans a.ix
  have bound := (r.regs .x3 (by decide)).trans ((a.regs .x3 (by decide)).trans d.plain)
  obtain ⟨z,st,b⟩ := store hi r.pc ix bound r.toValue
  refine ⟨z,extend a hi r b,?_⟩
  simpa only [List.nil_append,List.append_nil] using
    (steps_calls h first).trans (run.trans (steps_calls h st))

theorem prefix_calls (d : Input s t o l v xs) (h : Hash) (k : Nat) (hk : k ≤ (layer l.val).plain) :
    ∃ u, Live o u l (ends h s l v xs) k ∧
      PrefixCalls h image o u (columnCalls h l v (address s l) xs k) := by
  induction k with
  | zero =>
    obtain ⟨u,st,a⟩ := setup d (ends h s l v xs)
    exact ⟨u,a,steps_calls h st⟩
  | succ k ih =>
    have hi : k < (layer l.val).plain := hk
    obtain ⟨u,a,go⟩ := ih hi.le
    obtain ⟨z,b,step⟩ := turn_calls d a hi
    exact ⟨z,b,go.trans step⟩

theorem plain_calls (d : Input s t o l v xs) (h : Hash) :
    ∃ u, Done s o u l (ends h s l v xs) ∧
      PrefixCalls h image o u (columnCalls h l v (address s l) xs (layer l.val).plain) := by
  obtain ⟨u,a,go⟩ := prefix_calls d h _ le_rfl
  have pos : 0 < (layer l.val).plain := lt_of_lt_of_le (by decide) (size l).1
  refine ⟨u,⟨a.pc.trans (if_neg (lt_irrefl _)),⟨?_,a.lo,a.mid,a.mask⟩,a.ix,
    (a.regs .x3 (by decide)).trans d.plain, a.saved.trans d.index, ?_,a.small,
    a.rows le_rfl d.data,?_,a.regs,a.mem⟩,go⟩
  · rw [a.treeWord pos,d.tree,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [a.selector,d.ptr]
  · apply d.tables.keep
    intro p lo _
    have start : 8192 ≤ RankFront.start := by decide
    exact a.read le_rfl p (start.trans lo)

#print axioms turn_calls
#print axioms prefix_calls
#print axioms plain_calls
end Alias29.U2752.Verifier.Plain
