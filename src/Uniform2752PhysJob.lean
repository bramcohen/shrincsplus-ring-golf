import Uniform2752PhysPick

/-! Selection and the loop job of the redesigned signer. Both the executable
loop and the row cover use this same history filter. -/
set_option autoImplicit false
namespace Uniform2752.GiveUp.Phys
open ShrincsGolf OracleComp
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History)
open scoped Classical
noncomputable section

/-- The redesign's selection. -/
def selectPhys (mark : Digest.Mark) (fs : History Digest.Place) (a : BitVec 256) :
    Option Digest.Place :=
  (Digest.pick mark a).filter (fun p => decide (¬ Uniform2752.PhysSelect.excluded fs p))

theorem selectPhys_some {mark : Digest.Mark} {fs : History Digest.Place} {a : BitVec 256}
    {p : Digest.Place} (h : selectPhys mark fs a = some p) :
    Digest.pick mark a = some p ∧ ¬ Uniform2752.PhysSelect.excluded fs p := by
  unfold selectPhys at h
  cases e : Digest.pick mark a with
  | none => rw [e] at h; cases h
  | some q =>
    rw [e] at h
    by_cases x : Uniform2752.PhysSelect.excluded fs q
    · simp [Option.filter, x] at h
    · obtain rfl : q = p := by simpa [Option.filter, x] using h
      exact ⟨rfl, x⟩

variable {Out : Type} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

def jobPhys : Job Digest.Place Out where
  select := selectPhys mark
  visit := visit

#print axioms selectPhys_some
end
end Uniform2752.GiveUp.Phys
