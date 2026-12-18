import Alias29StartAfter
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 120000

def topFuel := 130*491159+104547528
def topBudget (c : ExecCost) := c.blocks ≤ 491159 ∧ c.calls ≤ c.blocks ∧
    c.cycles ≤ 130*c.blocks+104547528

structure Plan (A : Type) where
  root : OracleComp HashSpec (Option A)
  left : A → Node
  right : A → Node
  step : A → BitVec 256 → Loop.Body

variable {A : Type} (d : Plan A)

def Plan.program (s : MachineState) : OracleComp HashSpec (Option Loop.Sig) :=
  d.root >>= fun
    | none => pure none
    | some x => dispatch s (fresh (d.left x) (d.right x)) (d.step x)

structure Links (s : MachineState) (top : A → MachineState → Prop)
    (P : A → BitVec 256 → Loop.Guard) : Prop where
  tree : ∀ t, TreeCall s t →
    SimRun Sign.image t d.root topFuel (fun u a c =>
      topBudget c ∧ u.pc = 4136#64 ∧ match a with
        | none => u.getReg .x10 = 0#64
        | some v => Pass s u (d.left v) (d.right v) ∧ top v u)
  attempts : ∀ v a, Loop.Implements (d.step v a) (stream s a) (P v a)
  guard : ∀ v u, Pass s u (d.left v) (d.right v) → top v u → ∀ t,
      Loaded (st10 u) t (d.left v) (d.right v) → ∀ a, P v a (done t a)

def signFuel := 10+topFuel+afterFuel
def charged (t : MachineState) (a : Option Loop.Sig) (c : ExecCost) :=
  Loop.Done t a ∧ c.blocks ≤ 491160+2^26+26*7431667 ∧ c.calls ≤ c.blocks ∧
    c.cycles+1 ≤ 130*c.blocks + 104772528 + 118*2^26 + 26*992066495

variable {s : MachineState} {top : A → MachineState → Prop} {P : A → BitVec 256 → Loop.Guard}
theorem signRun (ini : Valid s) (h : Links d s top P) :
    SimRun Sign.image s (d.program s) signFuel charged := by
  obtain ⟨pre,tc⟩ := entry s ini.pc
  unfold Plan.program
  refine SimRun.splice (SimRun.steps_then pre (h.tree _ tc)) (by unfold signFuel;omega) ?_
  rintro u a c ⟨b,⟨pay,pc,branch⟩,hb,rfl⟩ _
  have avail : afterFuel ≤ signFuel - ((ExecCost.mk 10 10 0 0).add b).steps := by
    unfold signFuel
    simp only [ExecCost.add]
    omega
  have fee : ∀ z o f, afterCost z o f → f.steps ≤ afterFuel →
      charged z o (((ExecCost.mk 10 10 0 0).add b).add f) := by
    rintro z o f ⟨ok,bl,calls,cy⟩ _
    unfold topBudget at pay
    refine ⟨ok,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega
  cases a with
  | none => exact (stop pc branch).conseq avail fee
  | some v =>
    obtain ⟨pass,ctx⟩ := branch
    exact (go ini pc pass (h.attempts v) (h.guard v u pass ctx)).conseq avail fee

#print axioms signRun
end
end Alias29.Images.Startup
