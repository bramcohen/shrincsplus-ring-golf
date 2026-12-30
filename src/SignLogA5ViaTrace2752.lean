import SignLogA5ChainTrace2752
import HT3Marks2752

/-! Exact calls across the 22-chain loop. See SignLogA5GroupTrace2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark
open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {f d n X count g j : Nat} {es : List Node} {h : Hash}

theorem viaTrace (path : LeafAll.Via .sign h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    CallTrace .sign h s t (LeafAll.chainSteps .sign n d count)
      (calls h (Top.chains f (coefsOf n X) count d es)) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count
    exact CallTrace.steps (Steps.refl _)
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have m := from_table q hd a ends
      have first := chainTrace q a.bound hd (a.context q hd ends) (a.initial q hd)
      have follow := ih (count := count) (by omega) (a.next q hd) (ends.extend q hd m.endpoint)
      have trace := ((CallTrace.steps q.setupRun).trans first).trans follow
      have price : LeafAll.chainSteps .sign n d (count+1) =
          (22+46*n + LeafAll.instr .sign d) + LeafAll.chainSteps .sign n (d+1) count := by
        rw [LeafAll.chainSteps,LeafAll.chainSteps,Fold.total.eq_2,Nat.mul_succ]
        omega
      rw [price,Top.chains]
      simp only [calls_bind,calls_pure,List.append_nil]
      exact trace

theorem leafTrace (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) : ∃ t, Built h s t g j X ∧ CallTrace .sign h s t (leafSteps .sign g j)
      (calls h (Top.leafMarks (12*g+j) (coefsOf (digits g) X))) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u,setup,pc,digit,ends,ptr,regs,mem⟩ := leaf_start .sign entry.pc entry.leaf
  have first : AtChain .sign u (12*g+j) (digits g) 0 :=
    ⟨pc,⟨(regs _ (by decide)).trans entry.ports.mode,(regs _ (by decide)).trans entry.ports.input,
      (regs _ (by decide)).trans entry.ports.len,(regs _ (by decide)).trans entry.ports.output,
      (regs _ (by decide)).trans entry.ports.radix⟩,
      (regs _ (by decide)).trans entry.top,ends,digit,ptr⟩
  have inp : Inputs u (12*g+j) (digits g) X := by
    refine ⟨hf,(digit_range g).2,(regs _ (by decide)).trans entry.leaf,?_,
      (mem _).trans tree,?_⟩
    · rw [regs _ (by decide),entry.offset,show (12*g+j)%12 = j by unfold LeafMark.size at hj; omega]
    · intro i hi
      rw [← table i hi,LeafPoly.words,LeafPoly.words,mem,mem,mem]
  obtain ⟨v,loops,path,exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  obtain ⟨t,finish,out⟩ := dispatch (m := .sign) exit.pc exit.ends hj
    ((kept _ (by decide)).trans entry.dst) ((kept _ (by decide)).trans entry.leaf)
    ((kept _ (by decide)).trans entry.count) ((kept _ (by decide)).trans entry.offset)
  have runs : Runs .sign h s t (leafSteps .sign g j) (leafCycles .sign g j) 923 :=
    LeafAll.join (LeafAll.join (LeafAll.steps setup) loops) (LeafAll.steps finish)
  have inner := viaTrace (count := 22) (es := []) path rfl inp ⟨rfl,by simp⟩
  rw [LeafAll.chainSteps,(LeafAll.chain_prices .sign).1] at inner
  have trace := ((CallTrace.steps setup).trans inner).trans (CallTrace.steps finish)
  rw [List.nil_append,List.append_nil] at trace
  obtain ⟨w,built⟩ := HT3Marks.run entry hj tree table h
  have eq := built.retained.trace.unique ⟨_,_,runs⟩
  subst w
  exact ⟨t,built,trace⟩

#print axioms viaTrace
#print axioms leafTrace
end Alias29.U2752.Signer.HT3Marks.Ordered
