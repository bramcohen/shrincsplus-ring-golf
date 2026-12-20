import Uniform2754HighSourceOrderedEventOrdAdjRootWindow
/-!
The parent window as a `Finset (ZMod 2049)` and the Meet form of the adjacency fact.  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names; imports only OrdAdjRootWindow (integrated; brings `cc`, `step`, `kids`, `adj_root_parent_window`).
* `parWin p` = `{cc p + 1023, cc p + 1024, cc p + 1025, cc p + 1026}` : the parent-level credit window `As` of the chain (p = cc parent of the root kids), as a Finset of `cc` values,
  the shape that `Meet S rho := exists x in S, cc x in rho` takes.
* `mem_parWin_iff` : `v in parWin p` iff `v - cc p` is one of `1023, 1024, 1025, 1026`.
* `meet_parWin_of_adj` : a kid `z` of `S` with `cc z = cc (step p b) + e`, `e = 1` or `-1` gives `x in S` with `cc x in parWin p`  (so `Meet S (parWin p)`, hence `xiW = Xi`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def parWin (p : Site) : Finset (ZMod 2049) :=
  {cc p + 1023, cc p + 1024, cc p + 1025, cc p + 1026}

theorem mem_parWin_iff (p : Site) (v : ZMod 2049) :
    v ∈ parWin p ↔ (v - cc p = 1023 ∨ v - cc p = 1024 ∨ v - cc p = 1025 ∨ v - cc p = 1026) := by
  simp only [parWin, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
  · rintro (h | h | h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))

theorem meet_parWin_of_adj {S : Finset Site} (p : Site) (b : Bool) {z : Site} (hz : z ∈ kids S)
    (e : ZMod 2049) (he : e = 1 ∨ e = -1) (h : cc z = cc (step p b) + e) :
    ∃ x ∈ S, cc x ∈ parWin p := by
  obtain ⟨x, hx, hj⟩ := adj_root_parent_window p b hz e he h
  exact ⟨x, hx, (mem_parWin_iff p (cc x)).2 hj⟩

#print axioms mem_parWin_iff
#print axioms meet_parWin_of_adj

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
