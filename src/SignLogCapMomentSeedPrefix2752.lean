import SignLogCapMomentObs2752
import Uniform2752KeygenLaunch

/-! Relate a stopped run to the fixed-fuel trace of a live signer cut.
See FreshSeedSeen2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open KeygenPath (selfRunUntil stepCost)
open Uniform2752.Asked (calls calls_bind)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem stopped_calls_prefix (h : Hash) (im : Image) (stop : MachineState → Prop)
    (T L : ℕ) (z : MachineState) (room : T ≤ L)
    (live : (evalWithAnswerFn h (Riscv.execute im T z)).exit = .unfinished)
    (atStop : stop (evalWithAnswerFn h (Riscv.execute im T z)).state) :
    let run := selfRunUntil im stop L z
    stop (evalWithAnswerFn h run).1 ∧ calls h run <+: calls h (Riscv.execute im T z) := by
  dsimp only
  induction T generalizing L z with
  | zero =>
    rw [evaluated_execute_zero] at atStop
    have hs : stop z := atStop
    cases L with
    | zero => exact ⟨hs, List.nil_prefix⟩
    | succ L =>
      rw [selfRunUntil, if_pos hs]
      exact ⟨hs, List.nil_prefix⟩
  | succ T ih =>
    obtain ⟨fuel, rfl⟩ : ∃ fuel, L = fuel + 1 := ⟨L - 1, by omega⟩
    have room' : T ≤ fuel := Nat.le_of_succ_le_succ room
    by_cases hs : stop z
    · rw [selfRunUntil, if_pos hs]
      exact ⟨hs, List.nil_prefix⟩
    rcases hf : fetch im z with _ | ins
    · rw [evaluated_fetch_none h T hf] at live
      cases live
    rcases Classical.em (ins = .base .ECALL) with ec | ordinary
    · subst ins
      by_cases valid : z.getReg .x5 = 0 ∧ hashArgumentsValid z = true
      · have run := evaluated_hash_step h T hf valid.1 valid.2
        rw [run, Execution.charge_exit] at live
        rw [run] at atStop
        let next := writeHash z (h (hashInput z))
        change stop (evalWithAnswerFn h (Riscv.execute im T next)).state at atStop
        have rest := ih fuel next room' live atStop
        rw [selfRunUntil, if_neg hs, hf, execute_hash T hf valid.1 valid.2]
        simp only [valid.1, valid.2, decide_true, Bool.and_self, if_true,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_map,
          calls_bind, calls_query_bind, calls_map]
        exact ⟨rest.1, (List.prefix_cons_inj _).mpr rest.2⟩
      by_cases halt : z.getReg .x5 = 1#64
      · rw [evaluated_halt h T hf halt] at live
        split at live <;> cases live
      by_cases mode : z.getReg .x5 = 0
      · have bad : hashArgumentsValid z = false := by
          cases ans : hashArgumentsValid z
          · rfl
          · exact absurd ⟨mode, ans⟩ valid
        rw [evaluated_ecall_rejected h T hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h T hf mode halt] at live
      cases live
    rcases hstep : ordinaryStep z ins with _ | next
    · rw [evaluated_ordinary_none h T hf ordinary hstep] at live
      cases live
    have run := evaluated_ordinary_step h T hf hstep
    rw [run, Execution.charge_exit] at live
    rw [run] at atStop
    change stop (evalWithAnswerFn h (Riscv.execute im T next)).state at atStop
    have rest := ih fuel next room' live atStop
    have stoppedStep :
        selfRunUntil im stop (fuel + 1) z =
          (fun r => (r.1, (stepCost ins).add r.2)) <$> selfRunUntil im stop fuel next := by
      rw [selfRunUntil, if_neg hs, hf]
      split
      · contradiction
      next eq => exact absurd (Option.some.inj eq) ordinary
      next j _ eq =>
        have same : ins = j := Option.some.inj eq
        subst j
        rw [hstep]
    rw [stoppedStep, execute_ordinary T hf hstep, evalWithAnswerFn_map, calls_map, calls_map]
    exact rest

#print axioms stopped_calls_prefix
end
end Alias29.U2752.LogCap.Price
