import SignLogHT3LeafChain2752
import HT3Marks2752

/-! See SignLogHT3LeafSeek2752, leaf and group. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Marks
open Uniform2752.Asked (calls calls_bind calls_pure)
open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {f d n X count g j : Nat} {es : List Node} {h : Hash}

theorem via_calls (path : LeafAll.Via .sign h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    Part h s t (LeafAll.chainSteps .sign n d count)
      (calls h (Top.chains f (coefsOf n X) count d es)) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count
    rw [Top.chains,calls_pure]
    exact Part.empty (Retained.Trace.refl _ _)
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have m := from_table q hd a ends
      have head := chain_calls q a.bound hd (a.context q hd ends) (a.initial q hd)
      have tail := ih (count := count) (by omega) (a.next q hd) (ends.extend q hd m.endpoint)
      have cost : LeafAll.chainSteps .sign n d (count+1) =
          22+46*n + LeafAll.instr .sign d + LeafAll.chainSteps .sign n (d+1) count := by
        simp only [LeafAll.chainSteps,Nat.mul_succ,Fold.total]
        omega
      rw [cost]
      simp only [Top.chains,calls_bind,calls_pure,List.append_nil]
      exact head.trans tail

theorem leaf_calls (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) : ∃ t, Built h s t g j X ∧ Part h s t (leafSteps .sign g j)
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
  have body := via_calls (count := 22) (es := []) path rfl inp ⟨rfl,by simp⟩
  obtain ⟨w,built⟩ := Signer.HT3Marks.run entry hj tree table h
  have eq := built.retained.trace.unique ⟨_,_,runs⟩
  subst w
  refine ⟨t,built,?_⟩
  exact (Part.before ⟨_,_,LeafAll.steps setup⟩ body).after ⟨_,_,LeafAll.steps finish⟩

#print axioms via_calls
#print axioms leaf_calls
end Alias29.U2752.SignerLog.LeafSeek
