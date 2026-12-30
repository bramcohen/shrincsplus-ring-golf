import Uniform2752RetainedPrefixInterval

/-! Pairwise time separation handles ordinary requests. For a
continuation, exhibit the preceding request on that label and
exclude intervening requests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {I X : Type} [DecidableEq X] {n q u : ℕ}
    (o : Fin u) (B : Finset (Fin q)) (p : X → Interval)
    (a : Fin n → Request I (Fin q) X) (D : Finset I)
    (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (i : I) (l : Fin q) (t : Fin n)

theorem first_release (miss : ∀ r : Fin n, r < t → (a r).pick i ≠ l) :
    prior o B p (seen a D t.val i) l = initial o B l := by
  have e : (seen a D t.val i).1.val l = none := by
    cases h : (seen a D t.val i).1.val l with
    | none => rfl
    | some x =>
      obtain ⟨r,hr,_,eq,_⟩ := seen_source a D t.val i l x h
      exact (miss r hr eq).elim
  simp only [prior,release,e,Option.elim]

include time in
theorem prior_release (r : Fin n) (hr : r < t) (hit : (a r).pick i = l)
    (gap : ∀ z : Fin n, r < z → z < t → (a z).pick i ≠ l) :
    prior o B p (seen a D t.val i) l =
      .released (p (a r).key).finish (p (a r).key).dst := by
  cases h : (seen a D t.val i).1.val l with
  | none => exact (seen_unused a D t.val i l h stamp time r hr hit).elim
  | some x =>
    obtain ⟨z,hz,hk,eq,last⟩ := seen_source a D t.val i l x h
    have same : z = r := le_antisymm
      (le_of_not_gt fun less => gap z less hz eq)
      (le_of_not_gt fun less => last r less hr hit)
    subst z
    simp only [prior,release,h,Option.elim,hk]

theorem prior_earlier (m : ℕ)
    (first : l ∈ B → 0 < m)
    (past : ∀ r : Fin n, r < t → (a r).pick i = l → (p (a r).key).finish < m) :
    earlier m (prior o B p (seen a D t.val i) l) := by
  cases h : (seen a D t.val i).1.val l with
  | none =>
    simp only [prior,release,h,Option.elim,initial]
    split
    next he => exact first he
    exact trivial
  | some x =>
    obtain ⟨z,hz,hk,eq,_⟩ := seen_source a D t.val i l x h
    simp only [prior,release,h,Option.elim,earlier]
    rw [← hk]
    exact past z hz eq

#print axioms first_release
#print axioms prior_release
#print axioms prior_earlier
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
