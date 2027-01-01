import ReaderPassingCalls2752
import VerifierPlainGroup

/-! The actual list is the list of the ideal chain at every length.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.ChainDigit.Inline
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList)

theorem loop_calls (hc : CodeAt im base (code.take 39)) (hs : Inv o base p st n x s)
    (bound : st + n < 128) (h : Hash) :
    ∃ t, Output o base (evalWithAnswerFn h (ideal p st n x)) t ∧
      PrefixCalls h im s t (queryList h (ideal p st n x)) := by
  induction n generalizing st x s with
  | zero =>
    obtain ⟨t,steps,out⟩ := leave hc hs
    rw [ideal,evalWithAnswerFn_pure]
    exact ⟨t,out,steps_calls h steps⟩
  | succ n ih =>
    obtain ⟨first,op,valid,query⟩ := prepare hc hs bound
    have ready := ready_state hs
    obtain ⟨u,last,hu⟩ := reduce hc rfl ready (by omega) (h (p.query st x))
    obtain ⟨t,out,run⟩ := ih hu (by omega)
    have q := hash_calls h op ready.mode valid
    rw [query] at q
    rw [ideal,evalWithAnswerFn_bind]
    exact ⟨t,out,(steps_calls h first).trans (q.trans ((steps_calls h last).trans run))⟩

theorem run_calls (hc : CodeAt im base (code.take 39)) (pc : o.pc = base)
    (args : Args o p st n x) (bound : st + n < 128) (h : Hash) :
    ∃ t, Output o base (evalWithAnswerFn h (ideal p st n x)) t ∧
      PrefixCalls h im o t (queryList h (ideal p st n x)) := by
  obtain ⟨s,first,hs⟩ := enter hc pc args (by omega)
  obtain ⟨t,out,run⟩ := loop_calls hc hs bound h
  exact ⟨t,out,(steps_calls h first).trans run⟩

#print axioms loop_calls
#print axioms run_calls
end Alias29.U2752.ChainDigit.Inline
