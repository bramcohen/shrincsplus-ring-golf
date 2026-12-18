import Alias29Attempt
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 95000
set_option maxRecDepth 3000

variable {A : Type} {pre : Word → Accepted → OracleComp HashSpec (Option A)}
    {tree : Word → Accepted → A → OracleComp HashSpec Status}
    {q : Word → Query} {P : Guard}
    {prepared : Word → Accepted → A → MachineState → Prop}
    {pack : MachineState → Sig → Prop}
    {s : Hot.Filter} {n k : Nat} {i : Word} {x : Accepted} {t : MachineState}
def dispatch (pre : Word → Accepted → OracleComp HashSpec (Option A))
    (tree : Word → Accepted → A → OracleComp HashSpec Status) : Body :=
  fun i x => pre i x >>= fun
    | none => pure (.miss .leaf)
    | some a => tree i x a

def plus (c : ExecCost) (n : Nat) := c.add ⟨n,n,0,0⟩
def ahead (n : Nat) (c : ExecCost) := (ExecCost.mk n n 0 0).add c
theorem oneCost {c : ExecCost} (h : PreCost c) :
    StepBudget (ahead 1 (c.add (.zero))) := by
  unfold ahead StepBudget ExecCost.add ExecCost.zero
  unfold PreCost at h
  dsimp only
  omega
theorem jointCost {c d : ExecCost} {j l : Nat} (h : PreCost c) (g : TreeCost d) (hj : j ≤ 80004) (hl : l ≤ 80004) :
    StepBudget (ahead 1 (c.add (ahead 2 (d.add ⟨j,l,0,0⟩)))) := by
  unfold StepBudget
  unfold TreeCost at g
  unfold PreCost at h
  simp only [ahead,ExecCost.add]
  omega

theorem compose (ct : Contracts pre tree q P prepared pack) (st : Start P q s n k i x t) :
    SimRun Sign.image (st240 t) (dispatch pre tree i x) (stepFuel-1)
      (fun w o c => ResultOf P q s n k i x w o ∧ StepBudget (ahead 1 c)) := by
  unfold dispatch
  refine SimRun.splice (ct.first s n k i x t st) (by decide) ?_
  rintro u a c ⟨price,res⟩ hc
  cases a with
  | none =>
    refine (SimRun.of_steps_val (.miss .leaf : Status) (Steps.refl (image:=Sign.image) u)).conseq
      (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨res,oneCost price⟩
  | some b =>
    obtain ⟨entr,hp,h1⟩ := enterTree u res.1 res.2.1
    have run := ct.second s n k i x t b (treeEntry u) st res.2.2.2 hp h1 res.2.2.1
    have core : SimRun Sign.image (treeEntry u) (tree i x b) (treeFuel+80004)
        (fun w o d => ResultOf P q s n k i x w o ∧ StepBudget (ahead 1 (c.add (ahead 2 d)))) := by
      refine SimRun.then_steps_var run ?_
      rintro z o d ⟨cost,h⟩ _
      obtain ⟨j,l,v,ht,hj,hl,done⟩ := terminal ct.last h
      exact ⟨j,l,v,hj,ht,done,jointCost price cost hj hl⟩
    refine (SimRun.steps_then entr core).conseq (by unfold stepFuel treeFuel;unfold preFuel at hc;omega) ?_
    rintro _ _ _ ⟨_,result,_,rfl⟩ _
    exact result

theorem Contracts.implements (ct : Contracts pre tree q P prepared pack) :
    Implements (dispatch pre tree) q P := by
  intro t s n k i x h ok src
  have st : Start P q s n k i x t := ⟨h,ok,src⟩
  refine (SimRun.steps_then (enterPre t st.pc).1 (compose ct st)).conseq (by decide) ?_
  rintro _ _ _ ⟨_,result,_,rfl⟩ _
  exact result
#print axioms Contracts.implements
end
end Alias29.Images.Loop
