import Uniform2754HighSourceOrderedEventOrdRunsOfRot
/-!
Admissibility predicates on the run lengths, in terms of the sites (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names.

Piece 5 for `runsOf` (stacked on `OrdRunsOfRot`).

* `runsOfZ_allGe_one` : every run has length at least `1` (the CURRENT slice predicate `AllGe 1`, always true).
* `runsOfZ_length`    : the number of runs is the number of starts.
* `runLen_eq_one`     : a start with `c + 1` empty has run length `1`.
* `allGe_two_iff`     : `AllGe 2 (runsOfZ P)` (the NEXT slice predicate: every run has length at least `2`) holds exactly when
  `P` has no isolated chain value: every `c ∈ P` has `c - 1 ∈ P` or `c + 1 ∈ P` (`P` not the full cycle).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem runsOfZ_allGe_one (P : Finset (ZMod 2049)) : AllGe 1 (runsOfZ P) := by
  intro n hn
  rw [runsOfZ_eq] at hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
  exact runLen_pos (mem_startsOf.1 (mem_startVals.1 hv).2).1

theorem runsOfZ_length (P : Finset (ZMod 2049)) : (runsOfZ P).length = (startsOf P).card := by
  have h := congrArg Multiset.card (runsOfZ_coe P)
  rw [Multiset.coe_card, Multiset.card_map] at h
  exact h

theorem runLen_eq_one {P : Finset (ZMod 2049)} {c : ZMod 2049} (hc : c ∈ P) (h : c + 1 ∉ P) :
    runLen P c = 1 := by
  have h1 := runLen_pos hc
  by_contra hne
  have h2 : 1 < runLen P c := by omega
  have h3 := runLen_mem h2
  rw [Nat.cast_one] at h3
  exact h h3

theorem allGe_two_iff {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) :
    AllGe 2 (runsOfZ P) ↔ ∀ c ∈ P, c - 1 ∈ P ∨ c + 1 ∈ P := by
  constructor
  · intro h c hc
    by_contra hcon
    push_neg at hcon
    have hs : c ∈ startsOf P := mem_startsOf.2 ⟨hc, hcon.1⟩
    have hone := runLen_eq_one hc hcon.2
    have hv : c.val ∈ startVals P := by
      rw [mem_startVals, ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt c, hs⟩
    have hmem : runLen P c ∈ runsOfZ P := by
      rw [runsOfZ_eq]
      refine List.mem_map.2 ⟨c.val, hv, ?_⟩
      rw [ZMod.natCast_zmod_val]
    have := h _ hmem
    omega
  · intro hiso n hn
    rw [runsOfZ_eq] at hn
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
    obtain ⟨hcP, hc1⟩ := mem_startsOf.1 (mem_startVals.1 hv).2
    by_contra hlt
    have hone : runLen P (v : ZMod 2049) = 1 := by
      have := runLen_pos hcP
      omega
    have hend := run_end_not_mem hP (v : ZMod 2049)
    rw [hone, Nat.cast_one] at hend
    rcases hiso _ hcP with h | h
    · exact hc1 h
    · exact hend h

#print axioms runsOfZ_allGe_one
#print axioms runsOfZ_length
#print axioms runLen_eq_one
#print axioms allGe_two_iff
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
