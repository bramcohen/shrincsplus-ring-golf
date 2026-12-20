import Uniform2754HighSourceOrderedEventOrdRunsOfAdm
/-!
The `RunStruct`s of the one-date step (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Piece 6 for `runsOf` (stacked on `OrdRunsOfAdm`).  Dan's `OrdSliceStep` takes `cur nxt : Finset Site -> Option (List Nat)`.
* `curRS S = runsOf S` : the current slice, runs of any length at least `1` (always true), `none` only for the full cycle.
* `nxtRS S` : the next slice: `runsOf S` when every run has length at least `2`, else `none`.
* `nxtRS_eq_some` : `nxtRS S = some l <-> runsOf S = some l /\ AllGe 2 l`.
* `nxtRS_eq_some_iff_sites` : for `S` not full, `nxtRS S = some l <-> l = runsOfZ (S.image cc) /\ no isolated chain value`.
* `nxtRS_empty` : the empty slice is admissible with no runs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def curRS (S : Finset Site) : Option (List ℕ) := runsOf S

def nxtRS (S : Finset Site) : Option (List ℕ) :=
  match runsOf S with
  | none => none
  | some l => if AllGe 2 l then some l else none

theorem nxtRS_eq_some {S : Finset Site} {l : List ℕ} :
    nxtRS S = some l ↔ runsOf S = some l ∧ AllGe 2 l := by
  constructor
  · intro h
    unfold nxtRS at h
    rcases hr : runsOf S with _ | l'
    · rw [hr] at h
      simp at h
    · rw [hr] at h
      dsimp only at h
      split_ifs at h with hA
      · obtain rfl := Option.some.inj h
        exact ⟨rfl, hA⟩
  · rintro ⟨h1, h2⟩
    unfold nxtRS
    rw [h1]
    dsimp only
    rw [if_pos h2]

theorem nxtRS_eq_some_iff_sites {S : Finset Site} (h : ¬ IsFull S) {l : List ℕ} :
    nxtRS S = some l ↔
      l = runsOfZ (S.image cc) ∧ ∀ c ∈ S.image cc, c - 1 ∈ S.image cc ∨ c + 1 ∈ S.image cc := by
  rw [nxtRS_eq_some, runsOf_of_not_full h]
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl := Option.some.inj h1
    exact ⟨rfl, (allGe_two_iff (image_cc_ne_univ h)).1 h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    exact ⟨rfl, (allGe_two_iff (image_cc_ne_univ h)).2 h2⟩

theorem curRS_empty : curRS ∅ = some [] := runsOf_empty

theorem nxtRS_empty : nxtRS ∅ = some [] :=
  nxtRS_eq_some.2 ⟨runsOf_empty, allGe_nil 2⟩

theorem nxtRS_univ : nxtRS Finset.univ = none := by
  unfold nxtRS
  rw [runsOf_univ]

#print axioms nxtRS_eq_some
#print axioms nxtRS_eq_some_iff_sites
#print axioms curRS_empty
#print axioms nxtRS_empty
#print axioms nxtRS_univ
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource