import HT3LaunchImageCalls
import LeafRetained
import HonestCompressionBlocks
import SignLogFloorSpan2752
import HT3MarksChain
import HT3Marks2752
namespace Alias29.U2752.Signer.HT3Marks.Ordered
noncomputable section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls)
open HT3.Launch.Group (CallTrace)
open LeafMark (Runs Mode)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
def asked (h : Hash) (s : MachineState) (n : Nat) :=
  calls h (Riscv.execute Mode.sign.image n s)

variable {h : Hash} {s t : MachineState} {n c b : Nat} {qs : List Query}

theorem readout (a : CallTrace .sign h s t n qs) : asked h s n = qs := by
  have eq := a.path 0
  rw [Nat.zero_add] at eq
  change asked h s n = qs ++ [] at eq
  rwa [List.append_nil] at eq

theorem splitAt (a : Retained.Trace h s t n) (m : Nat) :
    asked h s (n+m) = asked h s n ++ asked h t m := by
  obtain ⟨_,_,path⟩ := a
  rw [Nat.add_comm n m]
  exact (CallTrace.of_run path).path m

theorem bound (a : Runs .sign h s t n c b) : (asked h s n).length ≤ b := by
  have eq := a 0
  rw [Nat.zero_add,evaluated_execute_zero] at eq
  have budget : (evalWithAnswerFn h (Riscv.execute Mode.sign.image n s)).compressions = b :=
    congrArg Execution.compressions eq
  rw [Riscv.execute_compressions,Alias29.Contest.compBlocks_eq_calls_add] at budget
  rw [asked,SignFloor.length_calls]
  exact le_trans (Nat.le_add_right _ _) budget.le

theorem saturated (a : Runs .sign h s t n c b)
    (inc : qs.Sublist (asked h s n)) (len : qs.length = b) : CallTrace .sign h s t n qs := by
  have eq := inc.eq_of_length (Nat.le_antisymm inc.length_le ((bound a).trans len.ge))
  rw [eq]
  exact CallTrace.of_run a
end
section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open HT3.Launch.Group (CallTrace)
open LeafMark
variable {h : Hash} {s t u : MachineState} {f d k g n : Nat} {es : List Node} {x : Node}

theorem chainSucc :
    calls h (Top.chain f d es k (n+1) x) =
      Top.stepQuery f d k es x :: calls h (Top.chain f d es (k+1) n (advance h f d k es x)) := by
  rw [Top.chain,calls_bind]
  simp only [calls_bind,calls_pure,List.append_nil]
  rfl

theorem chainLength : (calls h (Top.chain f d es k n x)).length = n := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih => rw [chainSucc,List.length_cons,ih]

theorem roundSublist (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    [Top.stepQuery f d k es x].Sublist (asked h s (Retained.price d k)) := by
  obtain ⟨v,path,pc,ports,st,ctx,pkt,_⟩ := prepare a hf hd hk h
  have small : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨w,run,_⟩ := answer_packet pc ports st ctx pkt hd small h
  obtain ⟨z,prep,_,op,p,valid,input,_⟩ := header_tree pc ports
  have q : hashInput z = Top.stepQuery f d k es x :=
    input.trans (pkt.query ctx.baseReg st ctx.tree small)
  have trace := CallTrace.single prep op p.mode valid q run (by decide)
  rw [show Retained.price d k = 6 + (2 + Retained.extra d k) + 19 by
    unfold Retained.price; omega,splitAt path,readout trace]
  exact List.sublist_append_right _ _

theorem suffixSublist (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    (calls h (Top.chain f d es k n x)).Sublist
      (asked h s (Fold.total (Retained.price d) k n + 15)) := by
  induction n generalizing s k x with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    obtain ⟨v,range,next,_⟩ := round a hf hd (by omega) h
    have left := roundSublist a hf hd (by omega) h
    have right := ih next (by omega)
    rw [chainSucc,Fold.total,Nat.add_assoc,splitAt range.trace]
    exact left.append right

theorem chainTrace (q : LeafAll.Chain .sign h s u f g d t)
    (hf : f < 412) (hd : d < 22) (ctx : Context t f d es)
    (node : NodeRegs t .x13 .x14 .x15 x) :
    CallTrace .sign h t u (LeafAll.instr .sign d)
      (calls h (Top.chain f d es 0 (Top.width d - 1) x)) := by
  have inc := suffixSublist ⟨q.ready,ctx,node⟩ hf hd h (Nat.zero_add _)
  have cost : Fold.total (Retained.price d) 0 (LeafMark.last d) + 15 =
      LeafAll.instr .sign d := by
    rw [LeafAll.instr,dif_pos hd]
    exact Retained.prices ⟨d,hd⟩
  rw [cost] at inc
  rw [← HT3Disclose.last_eq]
  exact saturated q.body inc chainLength
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3.Launch.Group (CallTrace)
open LeafMark
open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)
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
end
end
end Alias29.U2752.Signer.HT3Marks.Ordered
