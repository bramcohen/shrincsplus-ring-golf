import Uniform2752RetainedPrefixBetween

/-! Pairwise checks suffice for the timing of continuation
requests. A continuation has positive duration, so a request
cannot intervene between it and the prescribed release. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I X : Type} [DecidableEq X] {n q u : ℕ}
    (o : Fin u) (B : Finset (Fin q)) (p : X → Interval)
    (a : Fin n → Request I (Fin q) X) (D : Finset I)
    (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (i : I)

def preceding (r s : Interval) : Prop :=
  r.finish < s.start ∨ r.finish = s.start ∧ s.continued = true ∧ s.start < s.finish

theorem no_between {a b c : Interval}
    (left : preceding a b) (right : preceding b c) (span : b.start ≤ b.finish)
    (meet : a.finish = c.start) : False := by
  unfold preceding at left right
  omega

local notation "visit" => (fun r => p (Request.key (a r)))
local notation "label" => (fun r => Request.pick (a r) i)

include time in
theorem release_compatible (t : Fin n)
    (span : ∀ z, (visit z).start ≤ (visit z).finish)
    (past : ∀ r z, r < z → label r = label z → preceding (visit r) (visit z))
    (positive : (visit t).continued = false → 0 < (visit t).start)
    (linked : (visit t).continued = true →
      ((visit t).start = 0 ∧ (visit t).src = o.val ∧ label t ∈ B ∧
        (∀ r < t, label r ≠ label t)) ∨
      ∃ r < t, label r = label t ∧ (visit r).finish = (visit t).start ∧
        (visit r).dst = (visit t).src) :
    (visit t).compatible (prior o B p (seen a D t.val i) (label t)) := by
  unfold Interval.compatible
  split
  next yes =>
    rcases linked yes with ⟨zero,src,mem,miss⟩|⟨r,hr,hit,meet,site⟩
    · rw [first_release o B p a D i _ t miss,initial,if_pos mem,zero,src]
    have gap : ∀ z, r < z → z < t → label z ≠ label t := by
      intro z hz ht eq
      exact no_between (past r z hz (hit.trans eq.symm)) (past z t ht eq) (span z) meet
    rw [prior_release o B p a D stamp time i _ t r hr hit gap,meet,site]
  next no =>
    apply prior_earlier o B p a D i _ t _ (fun _ => positive (Bool.eq_false_iff.mpr no))
    intro r hr eq
    exact (past r t hr eq).resolve_right fun h => no h.2.1

#print axioms release_compatible
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
