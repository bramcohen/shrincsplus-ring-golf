import Alias29SignPhysical
import Alias29ColumnHandler

/-! UNTESTED. The calls charged to the machine signer, from the plan that simulates it.

The machine signer starts by a call to the hypertree root (`TreeCall`, ten steps after the entry), then the attempts; its first hash query is the first query of the plan root
`d.root`, not the salt query (that one comes after the root, at `pc = 4292`). The existing step is `Startup.execute`: for a plan `d` linked to the initial state, the machine
execution is `ExecSim` to `d.program`, and `ExecSim.hashCalls_eq` equates the number of calls on every answer path, also on the paths that end without output. This module
turns it into `usedAt h sk m = hashCalls h (d.program s)` and into the lower bound by the calls of the plan root. What remains for the first charged request is a premise on
the plan, named in the statement: that `Links` holds for the plan, and that its root makes a call on the answer path. Neither is shown here. -/
namespace Alias29.Images.Startup
open OracleComp OracleSpec ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section

/-- UNTESTED. For any submission the calls of a run are those of its execution; generic, so nothing concrete is unfolded. -/
theorem calls_run (sub : ShrincsGolf.Submission) (program : ShrincsGolf.Program) (input : ShrincsGolf.Input sub.sizes program) (h : Hash) :
    _root_.Alias29.Contest.calls h (sub.run program input) =
      _root_.Alias29.Contest.calls h
        (Riscv.execute (sub.image program) CYCLE_LIMIT (initialState sub program input)) := by
  unfold ShrincsGolf.Submission.run
  rw [_root_.Alias29.Contest.calls_bind]
  simp only [_root_.Alias29.Contest.calls_pure, Nat.add_zero]

/-- UNTESTED. For a plan linked to the initial state, the calls charged to the machine signer are those of the plan program, on every answer path. -/
theorem usedAt_eq_plan {A : Type} {d : Plan A} {top : A → MachineState → Prop}
    {P : A → BitVec 256 → Loop.Guard} (h : Hash) (sk : SecretKey) (m : Message)
    (L : Links d (initialState candidate .sign (sk,m)) top P) :
    Short2755.Primary.RootGame.Alias29.External.Projection.usedAt h sk m =
      hashCalls h (d.program (initialState candidate .sign (sk,m))) := by
  have run : _root_.Alias29.Contest.calls h (candidate.run .sign (sk,m)) =
      hashCalls h (d.program (initialState candidate .sign (sk,m))) := by
    have e : ∀ {α : Type} (p : OracleComp HashSpec α),
        _root_.Alias29.Contest.calls h p = hashCalls h p := fun _ => rfl
    rw [calls_run, e]
    exact (ExecSim.hashCalls_eq (Startup.execute (valid sk m) L) h)
  simp only [Short2755.Primary.RootGame.Alias29.External.Projection.usedAt,
    _root_.Alias29.Contest.machinePrograms,_root_.Alias29.Contest.calls_map]
  exact run

/-- UNTESTED. The calls of the plan root are charged to the signer. -/
theorem usedAt_ge_root {A : Type} {d : Plan A} {top : A → MachineState → Prop}
    {P : A → BitVec 256 → Loop.Guard} (h : Hash) (sk : SecretKey) (m : Message)
    (L : Links d (initialState candidate .sign (sk,m)) top P) :
    hashCalls h d.root ≤ Short2755.Primary.RootGame.Alias29.External.Projection.usedAt h sk m := by
  rw [usedAt_eq_plan h sk m L]
  unfold Plan.program
  rw [hashCalls_bind]
  exact Nat.le_add_right _ _

/-- UNTESTED. A plan whose root makes a call on the answer path gives one charged call, for every message. -/
theorem usedAt_pos_of_root {A : Type} {d : Plan A} {top : A → MachineState → Prop}
    {P : A → BitVec 256 → Loop.Guard} (h : Hash) (sk : SecretKey)
    (L : ∀ m, Links d (initialState candidate .sign (sk,m)) top P)
    (call : 1 ≤ hashCalls h d.root) :
    ∀ m, 1 ≤ Short2755.Primary.RootGame.Alias29.External.Projection.usedAt h sk m :=
  fun m => call.trans (usedAt_ge_root h sk m (L m))

#print axioms usedAt_eq_plan
#print axioms usedAt_ge_root
#print axioms usedAt_pos_of_root
end
end Alias29.Images.Startup
