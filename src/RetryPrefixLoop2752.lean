import RetryPrefix2752
import Uniform2752Loop
import HonestSaltProbability

/-! Apply the prefix-weighted retry recurrence to the actual loop on an
eager finite table and a separate tape of message answers. The table is
part of the environment being averaged, never part of the history. -/

namespace Uniform2752.RetryPrefix
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752.Loop (Job History)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

abbrev Env (D : Finset Query) (fuel : ℕ) :=
  (D → BitVec 256) × (Fin fuel → BitVec 256)

variable {D : Finset Query} {fuel slots : ℕ}

/-- Expose the tape at the fuel consecutive salt queries. Leave every
other answer unchanged. -/
def restore (s : MachineState) (h : Hash) {fuel : ℕ} (tape : Fin fuel → BitVec 256) : Hash :=
  Function.extend (fun i : Fin fuel => index s h i.val) tape h

def table (s : MachineState) {D : Finset Query} {fuel : ℕ} (x : Env D fuel) : Hash :=
  restore s (hide s (extend D ∅ x.1)) x.2

theorem restore_at (len : fuel ≤ 2^64) (s : MachineState) (h : Hash)
    (tape : Fin fuel → BitVec 256) (i : Fin fuel) :
    restore s h tape (index s h i.val) = tape i := by
  have inj : Function.Injective (fun j : Fin fuel => index s h j.val) := by
    unfold index
    exact stream_injective len s (h (seed s))
  exact inj.extend_apply tape h i

theorem restore_outside (len : fuel ≤ 2^64) (s : MachineState) (h : Hash)
    (tape : Fin fuel → BitVec 256) {q : Query} (hq : q ∉ Set.range (message s)) :
    restore s h tape q = h q := by
  apply Function.extend_apply' tape h q
  rintro ⟨i, rfl⟩
  apply hq
  unfold index
  exact ⟨_, (stream_index len s (h (seed s)) i).symm⟩

theorem restore_seed (len : fuel ≤ 2^64) (s : MachineState) (h : Hash)
    (tape : Fin fuel → BitVec 256) :
    restore s h tape (seed s) = h (seed s) := by
  refine restore_outside len s h tape ?_
  rintro ⟨r, e⟩
  exact seed_ne s r e

/-- Restoring the original salt answers agrees everywhere a local step
can read. Unqueried salts beyond the window may still be hidden. -/
theorem seen (len : fuel ≤ 2^64) (s : MachineState) (h : Hash) :
    Seen s h (restore s (hide s h) (fun i : Fin fuel => h (index s h i.val))) fuel := by
  have hs : hide s h (seed s) = h (seed s) := by
    apply (hidden s h).outside
    rintro ⟨r, e⟩
    exact seed_ne s r e
  constructor
  · intro q hq
    exact (restore_outside len s (hide s h) _ hq).trans ((hidden s h).outside q hq)
  · intro j hj
    have e : index s (hide s h) j = index s h j := by unfold index; rw [hs]
    let tape := fun i : Fin fuel => h (index s h i.val)
    exact (congrArg (fun q : Query => (restore s (hide s h) tape q : BitVec 256)) e.symm).trans
      (restore_at len s (hide s h) tape ⟨j,hj⟩)

variable {Pl Out : Type} (J : Job Pl Out) (m : Message) (s : MachineState)

def driver (fuel : ℕ) (h : Hash) : Visit (History Pl) Unit :=
  Loop.visitAt J m (start (h (seed s))) fuel h

def attempt (D : Finset Query) (fuel : ℕ) : Step (History Pl) (Env D fuel) :=
  fun n k fs x => driver J m s fuel (table s x) n k fs ()

def gaveUp (fuel slots : ℕ) (h : Hash) :=
  (evalWithAnswerFn h
    (Loop.loop J m (start (h (seed s))) fuel slots fuel 0 [])).isNone

theorem gaveUp_iff (fuel slots : ℕ) (h : Hash) :
    gaveUp J m s fuel slots h = true ↔
      exhausted (driver J m s fuel h) fuel slots [] (fun _ => ()) = true := by
  have e := Loop.gaveUp_iff J m (start (h (seed s))) fuel slots h fuel 0 []
    (Nat.zero_le _)
  rw [Nat.sub_zero] at e
  exact e

theorem failed_eq (x : Env D fuel) (slots : ℕ) :
    failed (attempt J m s D fuel) fuel slots [] x =
      if gaveUp J m s fuel slots (table s x) then 1 else 0 := by
  simp only [gaveUp_iff]
  rfl

/-- Transport the fixed-hash execution, before taking any average. -/
theorem replay {h g : Hash} (known : Seen s h g fuel)
    (locality : LocalStep s fuel slots (driver J m s fuel) h) :
    gaveUp J m s fuel slots g = true ↔ gaveUp J m s fuel slots h = true := by
  have eq (n k : ℕ) (hn : n ≤ fuel) (hk : k ≤ slots) (fs : History Pl) :
      exhausted (driver J m s fuel g) n k fs (fun _ => ()) =
      exhausted (driver J m s fuel h) n k fs (fun _ => ()) := by
    induction n generalizing k fs with
    | zero => rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k =>
        have use := locality n hn k hk fs g
          ⟨known.outside, fun j hj => known.prior j (by omega)⟩
        rw [exhausted, exhausted, use]
        cases driver J m s fuel h n k fs () with
        | issue => rfl
        | skip t => exact ih (k+1) (by omega) hk t
        | retry t => exact ih k (by omega) (by omega) t
  rw [gaveUp_iff, gaveUp_iff, eq fuel slots le_rfl le_rfl]

#print axioms restore_at
#print axioms restore_outside
#print axioms restore_seed
#print axioms seen
#print axioms gaveUp_iff
#print axioms failed_eq
#print axioms replay
end
end Uniform2752.RetryPrefix
