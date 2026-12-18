import Uniform2754ImagesSearchAttempt
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (TopTable Path State Instructions)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (pick blocked)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (seed : BitVec 128) (e : Context) (u : Setup) (c : Context) (f : Forest)
def stepReads (h : State Unit) (j stay : ℕ) (future : State Unit → ℕ) (a : Answer) :=
  match pick u.mark a with
  | none => stay
  | some s => if blocked (h.past j) s then stay else
    let v := searchAttempt seed e u a s (rawSearch c) (path s f)
    v.calls + match v.retry with
      | none => 0
      | some k => future (h.record j s k ())

theorem stepReadsBound (fallback : Path) (h : State Unit) (j stay stay' : ℕ)
    (next next' : State Unit → ℕ) (a : Answer)
    (le : stay ≤ stay') (m : ∀ b, next b ≤ next' b) :
    stepReads seed e u c f h j stay next a ≤
    stepCalls (instruction seed e u fallback) h j stay' next' a (fullSearch (c,fun _ => 0),f) := by
  cases p : pick u.mark a with
  | none => simpa only [stepReads,stepCalls,instruction,p] using le
  | some s =>
    by_cases b : blocked (h.past j) s
    · simpa only [stepReads,stepCalls,instruction,p,if_pos b] using le
    obtain ⟨r,v⟩ := searchAttemptBound seed e u fallback a s (rawSearch c) false (path s f)
    simp only [Bool.false_eq_true,if_false] at r v
    simp only [stepReads,stepCalls,instruction,p,if_neg b,directVisit,carried,←r]
    apply Nat.add_le_add v
    cases (searchAttempt seed e u a s (rawSearch c) (path s f)).retry with
    | none => exact le_rfl
    | some k => exact m _
#print axioms stepReadsBound
end
end Alias29.U2754.Images.Bank
