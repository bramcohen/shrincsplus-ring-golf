import Uniform2752RetainedPrefixSeen

/-! A source key determines its release. An unused label retains
its initial owner status. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {I L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X] {n : ℕ}
    (a : Fin n → Request I L X) (D : Finset I)
    (date site : X → ℕ) (b : L → Last)

def release (s : Ledger I L X) (l : L) : Last :=
  (s.1.val l).elim (b l) fun x => .released (date x) (site x)

theorem release_start (i : I) :
    release date site b (seen a D 0 i) = b := by
  funext l
  rfl

theorem release_step (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (t : Fin n) (i : I) :
    release date site b (seen a D (t.val+1) i) =
      Function.update (release date site b (seen a D t.val i)) ((a t).pick i)
        (.released (date (a t).key) (site (a t).key)) := by
  rw [seen_step]
  funext l
  by_cases h : l = (a t).pick i
  · subst l
    rw [Function.update_self]
    simp only [release,Request.record,Donor.History.update,if_true,Option.elim]
  have ne : (seen a D t.val i).1.val l ≠ some (a t).key := by
    intro src
    obtain ⟨r,hr,hk,_⟩ := seen_source a D t.val i l _ src
    have e := congrArg stamp hk
    rw [time,time] at e
    omega
  rw [Function.update_of_ne h]
  simp only [release,Request.record,Donor.History.update,if_neg h,if_neg ne]

theorem seen_unused (t : ℕ) (i : I) (l : L)
    (empty : (seen a D t i).1.val l = none)
    (stamp : X → ℕ) (time : ∀ r, stamp (a r).key = r.val) :
    ∀ r : Fin n, r.val < t → (a r).pick i ≠ l := by
  induction t with
  | zero => intro r hr; omega
  | succ t ih =>
    by_cases h : t < n
    · let z : Fin n := ⟨t,h⟩
      have ne : (seen a D t i).1.val l ≠ some (a z).key := by
        intro src
        obtain ⟨r,hr,hk,_⟩ := seen_source a D t i l _ src
        have e := congrArg stamp hk
        rw [time,time] at e
        exact (ne_of_lt hr) e
      rw [seen,dif_pos h] at empty
      change ((seen a D t i).1.update ((a z).pick i) (a z).key).val l = none at empty
      simp only [Donor.History.update,if_neg ne] at empty
      split at empty
      · contradiction
      next hl =>
        intro r hr
        by_cases e : r = z
        · subst r
          exact Ne.symm hl
        exact ih empty r (by have hne : r.val ≠ t := fun h => e (Fin.ext h); omega)
    rw [seen,dif_neg h] at empty
    exact fun r _ => ih empty r (by omega)

#print axioms release_step
#print axioms seen_unused
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
