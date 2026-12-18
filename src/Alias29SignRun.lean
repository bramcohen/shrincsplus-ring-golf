import Alias29SignExec
namespace Alias29.Images.Startup
open OracleComp OracleSpec ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 115000

def output (e : Execution) : Option Loop.Sig :=
  if e.exit = .success then some (readOutput candidate.sizes candidate.layout .sign e.state) else none

def agreement (e : Execution) (a : Option Loop.Sig) (blocks calls : Nat) :=
  output e = a ∧ e.compressions = blocks ∧ calls ≤ blocks ∧ blocks ≤ 491160+2^26+26*7431667 ∧
    e.cycles ≤ 130*blocks + 104772528 + 118*2^26 + 26*992066495 ∧ e.cycles < CYCLE_LIMIT

variable {A : Type} {d : Plan A} {s : MachineState} {top : A → MachineState → Prop}
    {P : A → BitVec 256 → Loop.Guard}
theorem execute (ini : Valid s) (h : Links d s top P) :
    ExecSim agreement (Riscv.execute Sign.image CYCLE_LIMIT s) (d.program s) := by
  refine (signRun d ini h).halt (by decide) ?_
  rintro t a c ⟨g,hb,hq,hc⟩ _
  have lim : c.cycles+1 < CYCLE_LIMIT := by unfold CYCLE_LIMIT;omega
  cases a with
  | none =>
    obtain ⟨f,k,b⟩ := g
    refine ⟨f,k,?_,rfl,hq,hb,hc,lim⟩
    simp only [output,b]
    rfl
  | some sig =>
    obtain ⟨f,k,b,sigEq⟩ := g
    refine ⟨f,k,?_,rfl,hq,hb,hc,lim⟩
    simp only [output,b,sigEq]
    rfl

#print axioms execute
end
end Alias29.Images.Startup
