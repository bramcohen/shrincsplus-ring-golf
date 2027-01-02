import Uniform2752InteriorJointPrefixNames

/-! JointLatestRank2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset Labels.Replay
set_option autoImplicit false
set_option maxHeartbeats 1800000
theorem phaseOrder (s t : Nat) (a b : Bool) (lt : s < t)
    (safe : s/4 = t/4 → a = true → b = false → False) :
    8*(s/4)+4*a.toNat+s%4 < 8*(t/4)+4*b.toNat+t%4 := by
  by_cases eq : s/4 = t/4
  · specialize safe eq
    cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> first | omega | exact False.elim (safe rfl rfl)
  cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
#print axioms phaseOrder

variable {ι Λ : Type} {S : Finset ι} {r t : ι → ℕ} {y : ι} {g : ι → Λ}

theorem latestFibre (hy : y ∈ S) (inj : Set.InjOn t ↑S)
    (order : ∀ x ∈ S, ∀ z ∈ S, g x = g z → (r x < r z ↔ t x < t z)) :
    latest S r y g (g y) = latest S t y g (g y) := by
  cases e : latest S r y g (g y) with
  | none =>
    symm
    apply latest_none.mpr
    intro x hx lt eq
    exact latest_none.mp e x hx ((order x hx y hy eq).mpr lt) eq
  | some x =>
    obtain ⟨hx,lt,eq,last⟩ := latest_spec e
    symm
    apply latest_eq inj hx ((order x hx y hy eq).mp lt) eq
    intro z hz lo hi lab
    exact last z hz ((order x hx z hz (eq.trans lab.symm)).mpr lo)
      ((order z hz y hy lab).mpr hi) lab

theorem movedLatest (tape : Tape Λ) (a : ι → Record Λ) (j N : ℕ) (tie : ι → ℕ)
    (hy : y ∈ S) (bound : ∀ x ∈ S, tie x < N)
    (inj : Set.InjOn (fun x => ordinal j N (a x) (tie x)) ↑S)
    (ties : ∀ x ∈ S, ∀ z ∈ S, (a x).date = (a z).date → (a x).label = (a z).label → x = z)
    (frame : ∀ x ∈ S, ∀ z ∈ S, (a x).date < (a z).date →
      (a x).date/4 = (a z).date/4 → shifted j (a x) = true → shifted j (a z) = false →
        Framed tape (a x) (a z))
    (f : ι → Λ) (pre : agrees S (fun x => ordinal j N (a x) (tie x)) y f (fun x => (a x).label)) :
    latest S (fun x => (a x).date) y (fun x => (a x).label) (a y).label =
      latest S (fun x => ordinal j N (a x) (tie x)) y f (a y).label := by
  rw [latest_agrees pre]
  apply latestFibre hy inj
  have forward : ∀ x ∈ S, ∀ z ∈ S, (a x).label = (a z).label → (a x).date < (a z).date →
      ordinal j N (a x) (tie x) < ordinal j N (a z) (tie z) := by
    intro x hx z hz lab lt
    apply phaseLt (bound x hx)
    unfold phase
    apply phaseOrder _ _ _ _ lt
    intro eq mx mz
    exact (frame x hx z hz lt eq mx mz).distinct lt (by omega) lab
  intro x hx z hz lab
  refine ⟨forward x hx z hz lab,?_⟩
  intro lt
  rcases lt_trichotomy (a x).date (a z).date with h|h|h
  · exact h
  · have eq := ties x hx z hz h lab
    subst z
    exact False.elim (lt_irrefl _ lt)
  · exact False.elim (lt_asymm lt (forward z hz x hx lab.symm h))

#print axioms latestFibre
#print axioms movedLatest
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
