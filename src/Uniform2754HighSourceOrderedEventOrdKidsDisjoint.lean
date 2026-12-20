import Uniform2754HighSourceOrderedEventOrdChainKids
import Mathlib.Tactic.LinearCombination
/-!
Distinct runs never share a kid (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib import.
Imports OrdChainKids (`chain_kids_interval`).

A run on the chain values `a .. a+n-1` has kids at `2 (a + s) - 2`, `s = 0 .. n` (`chain_kids_interval`).  Two runs
separated by at least one empty value have disjoint extended intervals `a .. a+n` and `b .. b+m`, and since `2` is
invertible mod `2049` they have no common kid (`kids_disjoint_of_sep`, `not_mem_kids_both`).  Consequence for the
one-date step: a site carries at most one kid hit of the current slice, so the doubled activity `2 kappa_t` occurs
only where a root kid falls on a kid site (at most two sites), and contiguous kid blocks come only from two runs at
chain offset `1024` or `1025` (OrdChainInterleave); all other kids alternate with background sites.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Distinct runs never share a kid -/

/-- The chain values `a + s`, `s <= n`, and `b + t`, `t <= m`, are the runs `a .. a+n-1`, `b .. b+m-1` extended by the
empty value after each; the hypothesis `hsep` says these extended intervals are disjoint, which holds when the runs are
separated by at least one empty value.  Then the two runs have no common kid: a common kid `z` has
`cc z = 2 (a + s) - 2 = 2 (b + t) - 2`, and `2` is invertible mod `2049`. -/
theorem kids_disjoint_of_sep {Y1 Y2 : Finset Site} {a b : ZMod 2049} {n m : ℕ}
    (h1 : ∀ y ∈ Y1, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (h2 : ∀ y ∈ Y2, ∃ t : ℕ, t < m ∧ cc y = b + (t : ZMod 2049))
    (hsep : ∀ s t : ℕ, s ≤ n → t ≤ m → a + (s : ZMod 2049) ≠ b + (t : ZMod 2049)) :
    Disjoint (kids Y1) (kids Y2) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨s, hs, e1⟩ := chain_kids_interval h1 z hz1
  obtain ⟨t, ht, e2⟩ := chain_kids_interval h2 z hz2
  have h3 : (2 : ZMod 2049) * (a + (s : ZMod 2049)) = 2 * (b + (t : ZMod 2049)) := by
    linear_combination e1.symm.trans e2
  have h4 : (1025 : ZMod 2049) * 2 = 1 := by decide
  have h5 : a + (s : ZMod 2049) = b + (t : ZMod 2049) := by
    have := congrArg (fun x => (1025 : ZMod 2049) * x) h3
    rwa [← mul_assoc, ← mul_assoc, h4, one_mul, one_mul] at this
  exact hsep s t hs ht h5

/-- A site is a kid of at most one of two separated runs: the kid-hit count is at most one. -/
theorem not_mem_kids_both {Y1 Y2 : Finset Site} {a b : ZMod 2049} {n m : ℕ}
    (h1 : ∀ y ∈ Y1, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (h2 : ∀ y ∈ Y2, ∃ t : ℕ, t < m ∧ cc y = b + (t : ZMod 2049))
    (hsep : ∀ s t : ℕ, s ≤ n → t ≤ m → a + (s : ZMod 2049) ≠ b + (t : ZMod 2049))
    {z : Site} (hz1 : z ∈ kids Y1) (hz2 : z ∈ kids Y2) : False :=
  Finset.disjoint_left.1 (kids_disjoint_of_sep h1 h2 hsep) hz1 hz2

#print axioms kids_disjoint_of_sep

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
