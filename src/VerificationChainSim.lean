import Alias29Sim
import StepsVerificationPaths

/-! §3.4. Compose whole-digit simulations with their caller instructions.
The numerical interface of `Alias29TreeChain.runChain_spec` is public.
Its code, ideal and machine invariant must be supplied by the caller.
The module containing that routine depends on excluded tables. -/

namespace Alias29.U2752.VerifyChains.Whole
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

/-- The ordinary bound does not include the HASH cycles. Both the
compression and call counts are exact. -/
def Bill (blocks ordinary : Nat) (c : ExecCost) :=
  c.cycles ≤ ordinary + ORACLE_QUERY_RISCV_CYCLES * blocks ∧
    c.blocks = blocks ∧ c.calls = blocks

theorem Bill.add {b o d p : Nat} {x y : ExecCost} (hx : Bill b o x) (hy : Bill d p y) :
    Bill (b+d) (o+p) (x.add y) := by
  unfold Bill at *
  simp only [ExecCost.add, Nat.mul_add]
  omega

variable {im : Image} {s : MachineState} {Y Z : Type} {d fee : Nat}

/-- Supply the whole-call simulation once. The caller can use its
register, memory and return-value guarantees in `P` to prove the exit
steps and the next invariant. Entry and exit share a per-digit fee. -/
def Call (im : Image) (s : MachineState) (ideal : OracleComp HashSpec Y)
    (save : Y → Z) (next : Z → MachineState → Prop) (d fee : Nat) :=
  ∃ (u : MachineState) (k before : Nat) (P : MachineState → Y → ExecCost → Prop),
    Steps im s k before u ∧ before ≤ fee ∧
    SimRun im u ideal (26 + 19*d) P ∧
    ∀ t a c, P t a c → c.steps ≤ 26 + 19*d →
      c.cycles ≤ 26 + (21 + ORACLE_QUERY_RISCV_CYCLES)*d ∧ c.blocks = d ∧ c.calls = d ∧
      ∃ l after v, Steps im t l after v ∧ before + after ≤ fee ∧ next (save a) v

theorem Call.run {ideal : OracleComp HashSpec Y} {save : Y → Z} {next : Z → MachineState → Prop}
    (call : Call im s ideal save next d fee) :
    SimRun im s (save <$> ideal) (26 + 19*d + fee)
      (fun v z c => next z v ∧ Bill d (26 + 21*d + fee) c) := by
  obtain ⟨u, k, before, P, enter, fits, body, leave⟩ := call
  have suffix : SimRun im u ideal (26 + 19*d + (fee-before))
      (fun v a c => next (save a) v ∧ Bill d (26 + 21*d + (fee-before)) c) := by
    refine body.then_steps_var ?_
    intro t a c hp hc
    obtain ⟨cycles, blocks, calls, l, after, v, exit, paid, done⟩ := leave t a c hp hc
    have := exit.le_cycles
    refine ⟨l, after, v, by omega, exit, done, ?_⟩
    rw [Nat.add_mul] at cycles
    simp only [Bill, ExecCost.add]
    omega
  have := enter.le_cycles
  refine ((SimRun.steps_then enter suffix).map save).conseq (by omega) ?_
  rintro v z c ⟨a, ⟨c', ⟨done, paid⟩, _, rfl⟩, rfl⟩ _
  refine ⟨done, ?_⟩
  unfold Bill at paid
  simp only [Bill, ExecCost.add]
  omega

/-- The accumulator type may depend on the number of completed
digits. In particular it can store the prefix of returned nodes. -/
def fold : (n : Nat) → (X : Nat → Type) →
    ((j : Fin n) → X j.val → OracleComp HashSpec (X (j.val+1))) → X 0 → OracleComp HashSpec (X n)
  | 0, _, _, x => pure x
  | n+1, X, f, x => f 0 x >>= fold n (fun k => X (k+1)) (fun j => f j.succ)

/-- Sum the actual lengths and caller allowances, including zero
digits. No per-round simulation or uniform worst digit is needed. -/
theorem vector {n : Nat} {X : Nat → Type} (inv : (k : Nat) → X k → MachineState → Prop)
    (d fee : Fin n → Nat) (f : (j : Fin n) → X j.val → OracleComp HashSpec (X (j.val+1)))
    (step : ∀ j x s, inv j.val x s →
      SimRun im s (f j x) (26 + 19*d j + fee j)
        (fun t y c => inv (j.val+1) y t ∧ Bill (d j) (26 + 21*d j + fee j) c)) :
    ∀ x s, inv 0 x s →
      SimRun im s (fold n X f x) (26*n + 19*(∑ j, d j) + ∑ j, fee j)
        (fun t y c => inv n y t ∧ Bill (∑ j, d j) (26*n + 21*(∑ j, d j) + ∑ j, fee j) c) := by
  induction n generalizing X with
  | zero =>
    intro x s hx
    rw [fold]
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hx, by simp [Bill]⟩
  | succ n ih =>
    intro x s hx
    have tail := ih (X := fun k => X (k+1)) (fun k => inv (k+1))
      (fun j => d j.succ) (fun j => fee j.succ) (fun j => f j.succ) (fun j => step j.succ)
    rw [fold, Fin.sum_univ_succ d, Fin.sum_univ_succ fee]
    have all := SimRun.bind (step 0 x s hx) (fun t y _ hy _ => tail y t hy.1)
    refine all.conseq (by simp only [Nat.mul_succ, Nat.mul_add]; omega) ?_
    rintro t y c ⟨u, a, c₁, c₂, first, _, last, _, rfl⟩ _
    refine ⟨last.1, ?_⟩
    have add := first.2.add last.2
    convert add using 1
    simp only [Nat.mul_succ, Nat.mul_add]
    omega

#print axioms Bill.add
#print axioms Call.run
#print axioms vector
end Alias29.U2752.VerifyChains.Whole
