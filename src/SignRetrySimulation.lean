import HonestRetryTape
import HonestPointwise
import IssuedPaths
import SignLoopTermination

/-! §3.2. If an abstract visit sequence issues, the RV64 signer must
succeed. This direction suffices to cover failure outside the key event.
The paths carry no signature or verification obligations. -/

namespace Alias29.SignRetry.Machine
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.SignLoop Alias29.U2752.Issued Alias29.Contest
set_option autoImplicit false

variable {S : Type} {im : Image} {h : Hash} {r : Registers} {fuel slots : Nat}
  {step : Visit S Unit} {ready : S → MachineState → Prop} {start : S} {entry : MachineState}

/-- The signer may succeed earlier. Otherwise a continuing machine state
must match the new abstract state and the register updates of this visit. -/
def After (im : Image) (r : Registers) (ready : S → MachineState → Prop)
    (u : MachineState) (d : Decision S) (v : MachineState) : Prop :=
  Halt im v ∨ match d with
    | .issue => False
    | .skip y => ready y v ∧ r.advance u v false
    | .retry y => ready y v ∧ r.advance u v true

/-- Only suffixes that eventually issue need a fault-free local path.
The two arguments passed to the visit are the decremented counters. -/
def Visits (im : Image) (h : Hash) (r : Registers) (fuel slots : Nat)
    (step : Visit S Unit) (ready : S → MachineState → Prop) : Prop :=
  ∀ n < fuel, ∀ k < slots, ∀ x u, ready x u → r.left slots (n+1) (k+1) u →
    exhausted step (n+1) (k+1) x (fun _ => ()) = false →
    Path h im False (After im r ready u (step n k x ())) u

theorem Visits.close (paths : Visits im h r fuel slots step ready) (fits : slots < 2^64)
    (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots) (x : S) (u : MachineState)
    (hu : ready x u) (count : r.left slots n k u)
    (live : exhausted step n k x (fun _ => ()) = false) :
    Path h im False (Halt im) u := by
  induction n generalizing k x u with
  | zero => simp [exhausted] at live
  | succ n ih =>
    cases k with
    | zero => simp [exhausted] at live
    | succ k =>
      refine (paths n hn k hk x u hu count live).bind ?_
      rintro v (ok | cont)
      · exact .next ok
      rw [exhausted] at live
      cases d : step n k x () with
      | issue => simp [d] at cont
      | skip y =>
        rw [d] at live cont
        exact ih (k+1) (by omega) hk y v cont.1 (Registers.decrease fits count cont.2) live
      | retry y =>
        rw [d] at live cont
        exact ih k (by omega) (by omega) y v cont.1 (Registers.decrease fits count cont.2) live

/-- Setup may already issue. Otherwise it initializes both counters.
There is no requirement on an exhausted run, even at entry. -/
def Simulates (im : Image) (h : Hash) (r : Registers) (fuel slots : Nat)
    (step : Visit S Unit) (start : S) (entry : MachineState) : Prop :=
  ∃ ready, Visits im h r fuel slots step ready ∧
    (exhausted step fuel slots start (fun _ => ()) = false →
      Path h im False (fun u => Halt im u ∨ ready start u ∧ r.start fuel u) entry)

theorem Simulates.issue (paths : Simulates im h r fuel slots step start entry)
    (fits : slots < 2^64) (live : exhausted step fuel slots start (fun _ => ()) = false) :
    Path h im False (Halt im) entry := by
  obtain ⟨_, visits, setup⟩ := paths
  refine (setup live).bind ?_
  rintro u (ok | ⟨hu, scan, limit, used⟩)
  · exact .next ok
  exact visits.close fits fuel slots le_rfl le_rfl start u hu
    (by simp [Registers.left, scan, limit, used]) live

theorem Simulates.exhausted_of_none {s : Submission} {i : Input s.sizes .sign}
    (paths : Simulates (s.image .sign) h r fuel slots step start (initialState s .sign i))
    (fits : slots < 2^64)
    (done : (evalWithAnswerFn h (execute (s.image .sign) CYCLE_LIMIT
      (initialState s .sign i))).exit ≠ .unfinished)
    (none : (evalWithAnswerFn h (s.run .sign i)).output = Option.none) :
    exhausted step fuel slots start (fun _ => ()) = true := by
  cases live : exhausted step fuel slots start (fun _ => ()) with
  | true => rfl
  | false =>
    have no := ((paths.issue fits live).sound (P := fun _ => True)
      (fun _ ok => ⟨ok, trivial⟩) CYCLE_LIMIT).2
    have fail := (s.run_output_eq_none_iff h .sign i).mp none
    cases e : (evalWithAnswerFn h (execute (s.image .sign) CYCLE_LIMIT
        (initialState s .sign i))).exit with
    | success => exact (fail e).elim
    | failure => exact (no e).elim
    | unfinished => exact (done e).elim

/-- The joint cover for a fixed-hash visit. Use the hash with this
message family hidden for `outside`. Eligibility concerns only the key
event. The actual signer and all its local paths use the full hash. -/
theorem cover {s : Submission} {p : Plan} (i : Input s.sizes .sign)
    (lost : OracleComp HashSpec Bool) (outside : Hash → Hash) (eligible : Hash → Prop)
    (visit : Hash → Visit S Unit) (init : Hash → S)
    (good : ∀ h : Hash, evalWithAnswerFn h lost = false → eligible (outside h))
    (paths : ∀ h : Hash, evalWithAnswerFn h lost = false →
      Simulates (s.image .sign) h r fuel slots (visit h) (init (outside h))
        (initialState s .sign i))
    (paid : Checked s p r fuel slots) (fits : slots < 2^64)
    (room : p.cycles fuel slots < CYCLE_LIMIT) :
    ∀ h : Hash,
      (fun a => a.1 = false ∧ a.2.output = none)
        (evalWithAnswerFn h (withKeyEvent lost (s.run .sign i))) →
      eligible (outside h) ∧ exhausted (visit h) fuel slots (init (outside h)) (fun _ => ()) = true := by
  intro h
  simp only [withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rintro ⟨ok, failed⟩
  exact ⟨good h ok, (paths h ok).exhausted_of_none fits
    (paid.not_unfinished fits room h i) failed⟩

#print axioms Visits.close
#print axioms Simulates.issue
#print axioms Simulates.exhausted_of_none
#print axioms cover
end Alias29.SignRetry.Machine
