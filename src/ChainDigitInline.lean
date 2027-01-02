import ChainDigitRound
import EvaluatedHashStep

/-! Run the inline chain against the same ideal computation as the
standalone routine. The endpoint moves fall through to the caller. -/
namespace Alias29.U2752.ChainDigit.Inline
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}

private theorem loop (hc : CodeAt im base (code.take 39)) (hs : Inv o base p st n x s)
    (bound : st + n < 128) (h : Hash) :
    ∃ t, Output o base (evalWithAnswerFn h (ideal p st n x)) t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + (4+19*n)) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel t)).charge (4+151*n) n := by
  induction n generalizing st x s with
  | zero =>
    obtain ⟨t,steps,out⟩ := leave hc hs
    rw [ideal,evalWithAnswerFn_pure]
    refine ⟨t,out,fun fuel => ?_⟩
    rw [Nat.mul_zero,Nat.add_zero,steps.execute,evalWithAnswerFn_map]
  | succ n ih =>
    obtain ⟨first,op,valid,query⟩ := prepare hc hs bound
    have ready := ready_state hs
    obtain ⟨u,last,hu⟩ := reduce hc rfl ready (by omega) (h (p.query st x))
    obtain ⟨t,out,run⟩ := ih hu (by omega)
    rw [ideal,evalWithAnswerFn_bind]
    refine ⟨t,out,fun fuel => ?_⟩
    rw [show fuel + (4+19*(n+1)) = fuel + (4+19*n) + 12 + 1 + 6 by omega,
      first.execute,evalWithAnswerFn_map,evaluated_hash_step h _ op ready.mode valid,
      query,last.execute,evalWithAnswerFn_map,run,charge_charge,charge_charge,charge_charge]
    rw [show (p.query st x).blocks = 1 by rfl, show ORACLE_QUERY_RISCV_CYCLES = 130 by rfl]
    congr 1 <;> omega

theorem run (hc : CodeAt im base (code.take 39)) (pc : o.pc = base)
    (args : Args o p st n x) (bound : st + n < 128) (h : Hash) :
    ∃ t, Output o base (evalWithAnswerFn h (ideal p st n x)) t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + (21+19*n)) o) =
        (evalWithAnswerFn h (Riscv.execute im fuel t)).charge (21+151*n) n := by
  obtain ⟨s,first,hs⟩ := enter hc pc args (by omega)
  obtain ⟨t,out,run⟩ := loop hc hs bound h
  refine ⟨t,out,fun fuel => ?_⟩
  rw [show fuel+(21+19*n) = fuel+(4+19*n)+17 by omega, first.execute,evalWithAnswerFn_map,
    run,charge_charge,← Nat.add_assoc 17]
  rw [Nat.zero_add]

end Alias29.U2752.ChainDigit.Inline
