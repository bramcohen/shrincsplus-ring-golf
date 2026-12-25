import SignVisitCounters
import Uniform2752Loop

/-! §§3.2 and 3.7. Connect the counter loop to the submitted signer and
the seeded 2,752 loop. The agreement here concerns whether a signature
is issued. The contents of a successful output require a separate proof. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open Alias29.SignRetry Alias29.SignRetry.Machine Alias29.Contest.SaltWire
open Uniform2752.Loop
set_option autoImplicit false

/-- The setup and the visit bodies use the same hash, including when
queries repeat. The machine starts with both abstract budgets positive. -/
structure Run {S : Type} (im : Image) (h : Hash) (p : Plan) (fuel slots : Nat)
    (step : Visit S Unit) (start : S) (entry : MachineState) : Prop where
  scans : 0 < fuel
  paid : 0 < slots
  fits : slots < 2^64
  reserve : 4 ≤ p.ordinary.finish
  paths : ∃ ready, Prefix im h (fun u => ready start u ∧ regs.start fuel u)
    entry p.blocks.entry p.ordinary.entry ∧ Bodies im h p fuel slots step ready

variable {S : Type} {im : Image} {h : Hash} {p : Plan} {fuel slots : Nat}
    {step : Visit S Unit} {x : S} {entry : MachineState}

theorem Run.simulates (run : Run im h p fuel slots step x entry) :
    Simulates im h regs fuel slots step x entry := by
  obtain ⟨ready, head, body⟩ := run.paths
  exact ⟨ready, body.visits run.fits, fun _ => head.path.bind fun _ ok => .next (.inr ok)⟩

theorem Run.close (run : Run im h p fuel slots step x entry) :
    Ends im h (exhausted step fuel slots x (fun _ => ())) entry
      (p.blocks.total fuel slots) (p.ordinary.total fuel slots) := by
  obtain ⟨ready, head, body⟩ := run.paths
  refine head.finish ?_
  rintro t ⟨ok, scan, limit, used⟩
  exact body.close run.fits run.reserve fuel slots le_rfl le_rfl run.scans run.paid
    x t ok (by simp [Registers.left, scan, limit, used])

private theorem rejected (path : Path h im False (HaltOne im) entry) :
    Path h im True (fun _ => False) entry := by
  induction path with
  | next endAt =>
    exact .stop trivial endAt.call (by rw [endAt.mode]; simp)
      (fun _ => by rw [endAt.code]; decide)
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss allow _ | fault allow _ _ _ | stop allow _ _ _ => exact allow.elim

variable {sub : Submission} {i : Input sub.sizes .sign}

/-- The cycle and compression bounds hold even for a truncated execution. -/
theorem Run.cost (run : Run (sub.image .sign) h p fuel slots step x (initialState sub .sign i)) :
    let e := evalWithAnswerFn h (sub.run .sign i)
    e.compressions ≤ p.blocks.total fuel slots ∧ e.cycles ≤ p.cycles fuel slots := by
  obtain ⟨hb, ho⟩ := run.close.cost.sound CYCLE_LIMIT
  have hc := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at hc
  dsimp only
  rw [sub.run_compressions, sub.run_cycles]
  exact ⟨hb, hc⟩

/-- Strict room excludes the interpreter's unfinished exit. In particular
a successful abstract visit cannot be hidden by the instruction limit. -/
theorem Run.none_iff (run : Run (sub.image .sign) h p fuel slots step x
    (initialState sub .sign i)) (room : p.cycles fuel slots < CYCLE_LIMIT) :
    (evalWithAnswerFn h (sub.run .sign i)).output = none ↔
      exhausted step fuel slots x (fun _ => ()) = true := by
  have cost := lt_of_le_of_lt run.cost.2 room
  rw [sub.run_cycles] at cost
  have done := fun unfinished => (not_le_of_gt cost)
    (execute_unfinished_steps_le _ h _ _ unfinished)
  have path := run.close.path
  rw [sub.run_output_eq_none_iff]
  cases d : exhausted step fuel slots x (fun _ => ()) <;> rw [d] at path
  · have no := (path.sound (P := fun _ => True) (fun _ ok => ⟨ok, trivial⟩) CYCLE_LIMIT).2
    cases e : (evalWithAnswerFn h (execute (sub.image .sign) CYCLE_LIMIT
        (initialState sub .sign i))).exit with
    | success => simp
    | failure => exact (no e).elim
    | unfinished => exact (done e).elim
  · have no := ((rejected path).sound (P := fun _ => False)
      (fun _ bad => bad.elim) CYCLE_LIMIT).1
    exact ⟨fun _ => rfl, fun _ => no⟩

/-- Use the seed query at the actual loaded state and the signer's
message. The visit proof still has to match selection and the updated
failure history under this hash. -/
theorem Run.loop_iff {Pl Out : Type} {J : Job Pl Out} {sk : SecretKey} {m : Message}
    (run : Run (sub.image .sign) h p fuel slots
      (visitAt J m (start (h (seed (initialState sub .sign (sk,m))))) fuel h) []
      (initialState sub .sign (sk,m))) (room : p.cycles fuel slots < CYCLE_LIMIT) :
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none ↔
      (evalWithAnswerFn h (loop J m (start (h (seed (initialState sub .sign (sk,m)))))
        fuel slots fuel 0 [])).isNone = true :=
  run.none_iff room |>.trans (gaveUp_iff J m _ fuel slots h fuel 0 [] (Nat.zero_le _)).symm

#print axioms Run.simulates
#print axioms Run.close
#print axioms Run.cost
#print axioms Run.none_iff
#print axioms Run.loop_iff
end Alias29.U2752.SignLoop.Counter
