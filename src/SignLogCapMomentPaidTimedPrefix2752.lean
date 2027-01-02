import SignLogCapMomentPaidOfferTrace2752
import SignLogCapMomentObs2752
import EvaluatedExecuteSplit

/-! Request lists with the actual unfinished endpoint at the same fuel.
See docs/reduction/SharedPaidTimedPrefix2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open KeygenPath (selfRunUntil selfRunUntil_sim)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.Offers (raw_calls_of_stopped_prefix)
open Uniform2752.Asked (calls)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (PrefixCalls)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

/-- The endpoint and the call decomposition are witnessed at one time. -/
def TimedCalls (h : Hash) (im : Image) (s t : MachineState) (qs : List Query) : Prop :=
  ∃ n, ((evalWithAnswerFn h (execute im n s)).exit = .unfinished ∧
    (evalWithAnswerFn h (execute im n s)).state = t) ∧
    ∀ fuel, calls h (execute im (fuel + n) s) = qs ++ calls h (execute im fuel t)

namespace TimedCalls

variable {h : Hash} {im : Image} {s t u : MachineState} {qs rs : List Query}

theorem toPrefixCalls (path : TimedCalls h im s t qs) : PrefixCalls h im s t qs := by
  obtain ⟨n,_,eq⟩ := path
  exact ⟨n,eq⟩

theorem trans (a : TimedCalls h im s t qs) (b : TimedCalls h im t u rs) :
    TimedCalls h im s u (qs ++ rs) := by
  obtain ⟨n,⟨live,mid⟩,left⟩ := a
  obtain ⟨k,⟨openEnd,endState⟩,right⟩ := b
  refine ⟨n+k, ?_, ?_⟩
  · rw [evaluated_execute_split, resume, if_pos live, mid]
    exact ⟨openEnd,endState⟩
  · intro fuel
    rw [show fuel + (n + k) = (fuel + k) + n by omega, left, right, List.append_assoc]

theorem of_steps {n c : ℕ} (run : Steps im s n c t) : TimedCalls h im s t [] := by
  refine ⟨n, ?_, ?_⟩
  · have path := run.execute 0
    rw [Nat.zero_add] at path
    rw [path, evalWithAnswerFn_map, evaluated_execute_zero]
    exact ⟨rfl,rfl⟩
  · intro fuel
    rw [run.execute fuel, calls_map, List.nil_append]

theorem of_hash {q : Query} (op : Issued.QueryAt im q s) :
    TimedCalls h im s (writeHash s (h q)) [q] := by
  refine ⟨1, ?_, ?_⟩
  · rw [show 1 = 0 + 1 by decide, evaluated_hash_step h 0 op.op op.mode op.valid, op.input,
      evaluated_execute_zero]
    exact ⟨rfl,rfl⟩
  · intro fuel
    rw [execute_hash fuel op.op op.mode op.valid, calls_query_bind, calls_map, op.input] <;> rfl

private theorem sim_identity (p : OracleComp HashSpec Execution) :
    ExecSim (fun a b _ _ => a = b) p p := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact .pure rfl
  | query_bind _ _ ih => exact .query_bind ih

/-- A stopped prefix using all of its fuel reaches the same state in raw execution. -/
theorem of_stopped_at_length {cut : MachineState → Prop} {n : ℕ}
    (path : Prefix SignerLog.image h cut s t n) (trace : TracePrefix h cut s t n qs) :
    ((evalWithAnswerFn h (execute SignerLog.image n s)).exit = .unfinished ∧
      (evalWithAnswerFn h (execute SignerLog.image n s)).state = t) ∧
    ∀ fuel, calls h (execute SignerLog.image (fuel+n) s) = qs ++ calls h (execute SignerLog.image fuel t) := by
  let e := evalWithAnswerFn h (selfRunUntil SignerLog.image cut n s)
  have timing := path 0
  rw [Nat.zero_add] at timing
  change (e.1, e.2.steps) = (t, n + 0) at timing
  have endState : e.1 = t := congrArg Prod.fst timing
  have count : e.2.steps = n := by simpa only [Nat.add_zero] using congrArg Prod.snd timing
  have sim := selfRunUntil_sim SignerLog.image cut n s n le_rfl
    (fun v => execute SignerLog.image (n - v.2.steps) v.1)
    (fun (a b : Execution) _ _ => a.state = b.state ∧ a.exit = b.exit) (by
      rintro u v c ⟨rfl,_⟩ _
      exact (sim_identity _).conseq (fun a b _ _ same => by subst b; exact ⟨rfl,rfl⟩))
  have aligned := sim.eval h
  rw [evalWithAnswerFn_bind] at aligned
  change (evalWithAnswerFn h (execute SignerLog.image n s)).state =
      (evalWithAnswerFn h (execute SignerLog.image (n - e.2.steps) e.1)).state ∧
    (evalWithAnswerFn h (execute SignerLog.image n s)).exit =
      (evalWithAnswerFn h (execute SignerLog.image (n - e.2.steps) e.1)).exit at aligned
  rw [count, Nat.sub_self, endState, evaluated_execute_zero] at aligned
  exact ⟨⟨aligned.2,aligned.1⟩,raw_calls_of_stopped_prefix path trace⟩

theorem of_stopped {cut : MachineState → Prop} {n : ℕ}
    (path : Prefix SignerLog.image h cut s t n) (trace : TracePrefix h cut s t n qs) :
    TimedCalls h SignerLog.image s t qs :=
  ⟨n,of_stopped_at_length path trace⟩

end TimedCalls

/-- Transfer the physical endpoint of a local unfinished prefix at its given length. -/
theorem timed_endpoint_after {D : Finset Query} (sk : SecretKey) (x : Sample D) {a n : ℕ}
    {t : MachineState} (live : runOpen SignerLog.sub sk x a)
    (finish : (evalWithAnswerFn (hashOf x)
      (execute SignerLog.image n (runState SignerLog.sub sk x a))).exit = .unfinished ∧
      (evalWithAnswerFn (hashOf x)
      (execute SignerLog.image n (runState SignerLog.sub sk x a))).state = t) :
    runOpen SignerLog.sub sk x (a+n) ∧ runState SignerLog.sub sk x (a+n) = t := by
  have endRun : runAt SignerLog.sub sk x (a+n) =
      (evalWithAnswerFn (hashOf x) (execute SignerLog.image n (runState SignerLog.sub sk x a))).charge
        (runAt SignerLog.sub sk x a).cycles (runAt SignerLog.sub sk x a).compressions := by
    unfold runAt
    rw [evaluated_execute_split]
    exact if_pos live
  unfold runOpen runState
  rw [endRun]
  exact finish

/-- Transfer a paid trace with its exact endpoint to a globally unfinished signer run. -/
theorem timed_calls_after {D : Finset Query} (sk : SecretKey) (x : Sample D) {a : ℕ}
    {t : MachineState} {qs : List Query} (live : runOpen SignerLog.sub sk x a)
    (path : TimedCalls (hashOf x) SignerLog.image (runState SignerLog.sub sk x a) t qs) :
    ∃ n, runOpen SignerLog.sub sk x (a+n) ∧ runState SignerLog.sub sk x (a+n) = t ∧
      calls (hashOf x) (execute SignerLog.image n (runState SignerLog.sub sk x a)) = qs := by
  obtain ⟨n,finish,splits⟩ := path
  obtain ⟨endLive,endState⟩ := timed_endpoint_after sk x live finish
  have eq := splits 0
  rw [Nat.zero_add] at eq
  change _ = qs ++ [] at eq
  exact ⟨n,endLive,endState,by simpa only [List.append_nil] using eq⟩

#print axioms TimedCalls.of_stopped
#print axioms TimedCalls.trans
#print axioms timed_calls_after

end Alias29.U2752.LogCap.Price
