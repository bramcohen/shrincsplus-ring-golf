import TreeLeafPrf2752
import EvaluatedExecuteSplit

/-! Extract the exact stopping state from a lockstep run at its step count.
Once this state is fixed, the evaluated execution split allows arbitrary
remaining fuel, including zero. -/

namespace Alias29.U2752.TreeLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
set_option autoImplicit false

variable {im : Image} {s : MachineState}

/-- An exact-cost lockstep segment yields a single intermediate state for all
continuations evaluated under the same deterministic answer function. -/
theorem fixed_prefix {α : Type} {ideal : OracleComp HashSpec α} {cost : ExecCost}
    {P : MachineState → α → Prop}
    (run : SimRun im s ideal cost.steps (fun t a k => P t a ∧ k = cost)) (h : Hash) :
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+cost.steps) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge cost.cycles cost.blocks) ∧
      P t (evalWithAnswerFn h ideal) := by
  have cut : ExecSim (fun e a _ _ => ∃ t, e = ⟨.unfinished,t,cost.cycles,cost.blocks⟩ ∧ P t a)
      (Riscv.execute im cost.steps s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run cost.steps le_rfl pure
    rintro t a k ⟨⟨post,rfl⟩,-⟩ -
    rw [Nat.sub_self,Riscv.execute]
    exact .pure ⟨t,rfl,post⟩
  obtain ⟨t, eq, post⟩ := cut.eval h
  refine ⟨t, ?_, post⟩
  intro fuel
  rw [Nat.add_comm, evaluated_execute_split, eq]
  rfl

/-- For each group of up to twelve leaves, stop after coefficient setup
with the ordered HASH answers supplied by the fixed function. -/
theorem run_group_fixed {p : Word} {g : Nat} {seed : BitVec 128}
    (hc : CodeAt im p code) (ready : Ready p s g) (hg : g < 35)
    (sk : Seed s seed) (h : Hash) :
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+(groupCost g).steps) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge (groupCost g).cycles
        (groupCost g).blocks) ∧
      Coefficients p t g (evalWithAnswerFn h (queries seed g)) ∧ Preserved s t g := by
  apply fixed_prefix (cost := groupCost g) (ideal := queries seed g)
    (P := fun t a => Coefficients p t g a ∧ Preserved s t g) _ h
  exact (run_group hc ready hg sk).conseq le_rfl (fun _ _ _ r _ => ⟨⟨r.1,r.2.1⟩,r.2.2⟩)

/-- First group, starting before the group registers have been set up. -/
theorem run_fixed {p : Word} {seed : BitVec 128}
    (hc : CodeAt im p code) (pc : s.pc = p) (tree : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+118) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge 1801 13) ∧
      Coefficients p t 0 (evalWithAnswerFn h (queries seed 0)) ∧ Preserved s t 0 := by
  apply fixed_prefix (cost := ⟨118,1801,13,13⟩) (ideal := queries seed 0)
    (P := fun t a => Coefficients p t 0 a ∧ Preserved s t 0) _ h
  exact (run hc pc tree key).conseq le_rfl (fun _ _ _ r _ => ⟨⟨r.1,r.2.1⟩,r.2.2⟩)

end Alias29.U2752.TreeLeaf
