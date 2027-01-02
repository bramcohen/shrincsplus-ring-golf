import SignLogCanonCalls2752
import SignLogCapMomentSharedNativeReplay2752
import EvaluatedHashStep
import EvaluatedOrdinaryStep

/-! The local stopped program has exactly the scheduled stage tape.
See docs/reduction/SharedStoppedNativeProgram2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)
open KeygenPath (selfRunUntil)
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls calls_pure)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4700000

private theorem raw_calls_stuck {im : Image} {s : MachineState} (h : Hash)
    (stuck : Canon.Stuck im (fun _ => False) s) (k : ℕ) : calls h (execute im k s) = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    rcases stuck with impossible | missing | ⟨op,bad⟩ | ⟨i,op,nonHash,failed⟩
    · exact impossible.elim
    · rw [execute,missing,calls_pure]
    · have invalid : ¬ ((s.getReg .x5 = 0 && hashArgumentsValid s) = true) := by
        simpa using bad
      rw [execute,op,if_neg invalid]
      split <;> rfl
    · rw [execute_pure_ordinary_none k op nonHash failed,calls_pure]

/-- A stopped program consumes exactly the raw requests up to its cut, exit or horizon. -/
theorem stopped_calls_at_raw_boundary (im : Image) (h : Hash) (P : MachineState → Prop) :
    ∀ d k (s : MachineState), d ≤ k →
      (∀ j < d, (evalWithAnswerFn h (execute im j s)).exit = .unfinished ∧
        ¬ P (evalWithAnswerFn h (execute im j s)).state) →
      (d = k ∨ (evalWithAnswerFn h (execute im d s)).exit ≠ .unfinished ∨
        P (evalWithAnswerFn h (execute im d s)).state) →
      calls h (selfRunUntil im P k s) = calls h (execute im d s) := by
  intro d
  induction d with
  | zero =>
    intro k s _ _ end_
    rcases end_ with rfl | closed | hit
    · rfl
    · exact (closed rfl).elim
    · exact Canon.stuck_calls (h := h) (.inl hit) k
  | succ d ih =>
    intro k s size quiet boundary
    cases k with
    | zero => omega
    | succ k =>
      have go : ¬ P s := (quiet 0 (Nat.zero_lt_succ _)).2
      have smaller : d ≤ k := Nat.le_of_succ_le_succ size
      have tail {t : MachineState} {ticks blocks : ℕ}
          (step : ∀ j, evalWithAnswerFn h (execute im (j+1) s) =
            (evalWithAnswerFn h (execute im j t)).charge ticks blocks) :
          calls h (selfRunUntil im P k t) = calls h (execute im d t) := by
        apply ih k t smaller
        · intro j before
          have raw := quiet (j+1) (Nat.succ_lt_succ before)
          rw [step,Execution.charge_exit,Execution.charge_state] at raw
          exact raw
        · rcases boundary with time | closed | hit
          · exact .inl (Nat.succ.inj time)
          · rw [step,Execution.charge_exit] at closed
            exact .inr (.inl closed)
          · rw [step,Execution.charge_state] at hit
            exact .inr (.inr hit)
      rcases Canon.cases_of (im := im) (cut := P) s with stuck | ⟨_,op,mode,valid⟩ | ⟨inst,t,_,op,step⟩
      · have raw : Canon.Stuck im (fun _ => False) s := stuck.elim (fun hit => (go hit).elim) Or.inr
        exact (Canon.stuck_calls (h := h) stuck (k+1)).trans (raw_calls_stuck h raw (d+1)).symm
      · have issued := Canon.hash_step (h := h) go op mode valid k
        change Canon.L im P h s (k+1) = _
        rw [issued.1,execute_hash d op mode valid,calls_query_bind,calls_map]
        exact congrArg (List.cons (hashInput s))
          (tail (fun j => evaluated_hash_step h j op mode valid))
      · have ordinary := Canon.ordinary_step (h := h) go op step k
        change Canon.L im P h s (k+1) = _
        rw [ordinary.1,execute_ordinary d op step,calls_map]
        exact tail (fun j => evaluated_ordinary_step h j op step)

/-- With the stage context pinned, this fixed local program is the exact scheduled tape. -/
theorem shared_stage_stopped_program_calls {D : Finset Query} {α : Type} (sk : SecretKey)
    (top : OracleComp HashSpec α) (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (j : Level) (s : Fin 3) (n : ℕ)
    (g : D → BitVec 256) {a : ℕ} (fuel : a < CYCLE_LIMIT) (live : runOpen sub sk (m,g) a) :
    let run := runC sk top m i r0
    let next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j next n
    let b := Chain.firstAfter run stop a g
    let context := ctxOf sk top m i r0 g
    let P := fun v => next n context v ∨ readyC sk m i tree0 mark0 j context v
    let u := runState sub sk (m,g) a
    calls (hashOf ((m,g) : Sample D)) (selfRunUntil image P (CYCLE_LIMIT-a) u) =
      calls (hashOf ((m,g) : Sample D)) (execute image (b-a) u) := by
  intro run next stop b context P u
  let x : Sample D := (m,g)
  let h := hashOf x
  have capStop : stop CYCLE_LIMIT (run g CYCLE_LIMIT) := .inl (fun op => (Nat.lt_irrefl _) op.1)
  have found : ∃ r, a ≤ r ∧ stop r (run g r) := ⟨CYCLE_LIMIT,fuel.le,capStop⟩
  have before : b ≤ CYCLE_LIMIT := by
    by_contra after
    exact (Chain.firstAfter_min (run := run) (P := stop) fuel.le (Nat.lt_of_not_ge after)) capStop
  have above : a ≤ b := Chain.le_firstAfter run stop a g
  have stopB : stop b (run g b) := Chain.firstAfter_spec (run := run) found
  let d := b-a
  have atEnd : a+d = b := by dsimp only [d]; omega
  have adjust (r : ℕ) : runAt sub sk x (a+r) =
      (evalWithAnswerFn h (execute image r u)).charge
        (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
    unfold runAt
    rw [evaluated_execute_split]
    exact if_pos live
  have exitEq (r : ℕ) : (run g (a+r)).1.exit = (evalWithAnswerFn h (execute image r u)).exit := by
    change (runAt sub sk x (a+r)).exit = _
    rw [adjust,Execution.charge_exit]
  have stateEq (r : ℕ) : (run g (a+r)).1.state = (evalWithAnswerFn h (execute image r u)).state := by
    change (runAt sub sk x (a+r)).state = _
    rw [adjust,Execution.charge_state]
  apply stopped_calls_at_raw_boundary image h P d (CYCLE_LIMIT-a) u (by dsimp only [d]; omega)
  · intro r early
    have quiet : ¬ stop (a+r) (run g (a+r)) :=
      Chain.firstAfter_min (run := run) (P := stop) (Nat.le_add_right _ _) (by omega)
    have native : openC (a+r) (run g (a+r)) := by
      by_contra closed
      exact quiet (.inl closed)
    constructor
    · exact (exitEq r).symm.trans native.2
    · intro hit
      apply quiet
      apply Or.inr
      change P (run g (a+r)).1.state
      rwa [stateEq]
  · by_cases limit : b = CYCLE_LIMIT
    · exact .inl (by dsimp only [d]; rw [limit])
    · have below : b < CYCLE_LIMIT := Nat.lt_of_le_of_ne before limit
      have reached : stop (a+d) (run g (a+d)) := by rwa [atEnd]
      rcases reached with closed | hit
      · refine .inr (.inl fun running => closed ⟨by rwa [atEnd],(exitEq d).trans running⟩)
      · refine .inr (.inr ?_)
        change P (run g (a+d)).1.state at hit
        rwa [stateEq] at hit

#print axioms stopped_calls_at_raw_boundary
#print axioms shared_stage_stopped_program_calls

end
end Alias29.U2752.LogCap.Price
