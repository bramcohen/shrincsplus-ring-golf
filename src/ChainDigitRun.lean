import ChainDigitRound

/-! The routine simulates the ordinary digit's recursive oracle
computation, including the zero digit. The exact bill includes RET.
Getting to the routine and using its result are caller instructions. -/

namespace Alias29.U2752.ChainDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
set_option autoImplicit false

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}

/-- Each nonempty round makes one one-block call. The other 18
instructions cost 21 cycles, including one REMU. -/
theorem one (hc : CodeAt im base code) (hs : Inv o base p st (n+1) x s)
    (bound : st + (n+1) < 128) :
    SimRun im s (hQuery (p.query st x)) 19 (fun t a c =>
      Inv o base p (st+1) n (advance a) t ∧
      c = ⟨19, 21 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨first, op, valid, query⟩ := prepare hc hs bound
  have hu := ready_state hs
  have hash := SimRun.steps_then first (SimRun.of_hash op hu.mode valid query)
  refine SimRun.then_steps_var (M := 12) hash ?_
  rintro v a c ⟨d, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨t, last, ht⟩ := reduce hc rfl hu (by omega) a
  exact ⟨12, 15, t, le_rfl, last, ht, rfl⟩

theorem loop (hc : CodeAt im base code) (hs : Inv o base p st n x s)
    (bound : st + n < 128) :
    SimRun im s (ideal p st n x) (5 + 19*n) (fun t y c =>
      Output o y t ∧ c = ⟨5 + 19*n, 5 + (21 + ORACLE_QUERY_RISCV_CYCLES)*n, n, n⟩) := by
  induction n generalizing st x s with
  | zero =>
    obtain ⟨t, steps, out⟩ := leave hc hs
    rw [ideal]
    refine (SimRun.of_steps_val x steps).conseq le_rfl ?_
    rintro v y c ⟨rfl, rfl, rfl⟩ _
    exact ⟨out, rfl⟩
  | succ n ih =>
    rw [ideal]
    have run := SimRun.bind (one hc hs bound)
      (fun t a _ h _ => ih h.1 (by omega))
    refine run.conseq (by omega) ?_
    rintro t y c ⟨u, a, c₁, c₂, ⟨_, rfl⟩, _, ⟨out, rfl⟩, _, rfl⟩ _
    refine ⟨out, ?_⟩
    simp only [ExecCost.add, Nat.mul_succ, ExecCost.mk.injEq]
    omega

/-- Exact whole-call simulation. The postcondition carries the
returned node and preserves the register and memory frame. -/
theorem run (hc : CodeAt im base code) (pc : o.pc = base) (args : Args o p st n x)
    (bound : st + n < 128) :
    SimRun im o (ideal p st n x) (22 + 19*n) (fun t y c =>
      Output o y t ∧ c = ⟨22 + 19*n, 22 + (21 + ORACLE_QUERY_RISCV_CYCLES)*n, n, n⟩) := by
  obtain ⟨s, first, hs⟩ := enter hc pc args (by omega)
  refine (SimRun.steps_then first (loop hc hs bound)).conseq (by omega) ?_
  rintro t y c ⟨d, ⟨out, rfl⟩, _, rfl⟩ _
  refine ⟨out, ?_⟩
  simp only [ExecCost.add, ExecCost.mk.injEq]
  omega

#print axioms one
#print axioms loop
#print axioms run
end Alias29.U2752.ChainDigit
