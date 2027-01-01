import Uniform2754StatusKey
import Alias29Rv
/-!
# Status §2.3, per-hash route: path cleanliness gives `Avoids`

`PathAll h P p`: every query on the answer path of `h` through `p` satisfies `P` (the pattern
of `Alias29.Images.Select.clean`). `pathAll_eval`: two oracles that agree on `P` give the same
value. `pathAll_avoids`: path cleanliness at every oracle gives `Avoids`, and
`machine_avoids` does the same for the machine key run. `CleanRuns` is the clean twin of a
per-hash `Runs`, with `trans`, `ordinary` (from `Steps.execute`) and `call` (from
`execute_hash`, needing `P (hashInput s)`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (Avoids)

theorem pathAll_eval {α : Type} (h k : Hash) (P : Query → Prop) (p : OracleComp HashSpec α)
    (hp : PathAll h P p) (agree : ∀ q, P q → h q = k q) :
    evalWithAnswerFn h p = evalWithAnswerFn k p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change P q ∧ PathAll h P (f (h q)) at hp
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    change evalWithAnswerFn h (f (h q)) = evalWithAnswerFn k (f (k q))
    rw [← agree q hp.1]
    exact ih _ hp.2

theorem pathAll_avoids {α : Type} (Var : Query → Prop) (p : OracleComp HashSpec α)
    (hp : ∀ h, PathAll h (fun q => ¬ Var q) p) : Avoids Var p :=
  fun h₁ h₂ agree => pathAll_eval h₁ h₂ _ p (hp h₁) agree

theorem pathAll_bind {α β : Type} (h : Hash) (P : Query → Prop) (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    PathAll h P (p >>= f) ↔ PathAll h P p ∧ PathAll h P (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact ⟨fun x => ⟨trivial, x⟩, fun x => x.2⟩
  | query_bind q k ih =>
    rw [bind_assoc]
    change (P q ∧ PathAll h P (k (h q) >>= f)) ↔
      (P q ∧ PathAll h P (k (h q))) ∧ PathAll h P (f (evalWithAnswerFn h (HashSpec.query q >>= k)))
    rw [evalWithAnswerFn_bind, ih]
    change _ ↔ _ ∧ PathAll h P (f (evalWithAnswerFn h (k (h q))))
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem pathAll_map {α β : Type} (h : Hash) (P : Query → Prop) (p : OracleComp HashSpec α)
    (g : α → β) : PathAll h P (g <$> p) ↔ PathAll h P p := by
  rw [map_eq_bind_pure_comp, pathAll_bind]
  exact ⟨fun x => x.1, fun x => ⟨x, trivial⟩⟩

/-- The machine key run reads no `Var` query if, at every oracle, its execution is clean. -/
theorem machine_avoids (s : Submission) (sk : SecretKey) (Var : Query → Prop)
    (hp : ∀ h, PathAll h (fun q => ¬ Var q)
      (Riscv.execute (s.image .keygen) CYCLE_LIMIT (initialState s .keygen sk))) :
    Avoids Var (_root_.Alias29.Contest.machinePrograms s .keygen sk) := by
  apply pathAll_avoids
  intro h
  show PathAll h _ ((·.output) <$> s.run .keygen sk)
  rw [pathAll_map]
  unfold ShrincsGolf.Submission.run
  rw [pathAll_bind]
  exact ⟨hp h, trivial⟩

/-! ## The clean twin of `Runs` -/

theorem CleanRuns.trans {im : Image} {h : Hash} {P : Query → Prop} {s t u : MachineState} {a b : Nat}
    (x : CleanRuns im h P s t a) (y : CleanRuns im h P t u b) : CleanRuns im h P s u (a + b) := by
  intro fuel hu
  rw [show fuel + (a + b) = (fuel + b) + a by omega]
  exact x _ (y fuel hu)

theorem CleanRuns.ordinary {im : Image} {h : Hash} {P : Query → Prop} {s t : MachineState} {a c : Nat}
    (trace : Steps im s a c t) : CleanRuns im h P s t a := by
  intro fuel hu
  rw [trace.execute fuel, pathAll_map]
  exact hu

theorem CleanRuns.call {im : Image} {h : Hash} {P : Query → Prop} {s : MachineState}
    (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (valid : hashArgumentsValid s = true) (hP : P (hashInput s)) :
    CleanRuns im h P s (writeHash s (h (hashInput s))) 1 := by
  intro fuel hu
  rw [execute_hash fuel op mode valid]
  exact ⟨hP, (pathAll_map h P _ _).2 hu⟩

/-- A halting `ECALL` ends every run cleanly. -/
theorem halt_clean {im : Image} {h : Hash} {P : Query → Prop} {s : MachineState} (fuel : Nat)
    (op : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 1#64) :
    PathAll h P (Riscv.execute im (fuel + 1) s) := by
  rw [execute_halt fuel op mode]
  trivial

#print axioms pathAll_eval
#print axioms pathAll_bind
#print axioms machine_avoids
#print axioms CleanRuns.trans
#print axioms CleanRuns.ordinary
#print axioms CleanRuns.call
#print axioms halt_clean

end Uniform2754.StatusPath
