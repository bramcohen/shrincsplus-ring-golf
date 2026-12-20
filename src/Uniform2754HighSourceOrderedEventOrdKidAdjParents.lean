import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
Two kids at consecutive `cc` come from parents half a cycle apart.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdChainCoord (`cc`, `cc_step`) and SetRec (`kids`, `mem_kids`), both integrated.
`kid_adj_parents` : `cc (step x' b') = cc (step x b) + 1` gives `cc x' - cc x = 1025 + (b' - b)` in `ZMod 2049` (`2 * 1025 = 1`).
`kids_adj_parents` : if two kids `z, z'` of `S` have `cc z' = cc z + 1`, there are parents `x, x' in S` with `cc x' - cc x` equal to
`1024`, `1025` or `1026`.  So in the PLAIN `cc` line a heavy stretch of two or more consecutive sites contains kids of two parents that are
`1024 .. 1026` apart: kids of ONE run of fewer than 1025 values are never adjacent (stride 2), and a stretch of length `>= 2` involves two runs
(interleaved, half a cycle apart) or one run of at least 1025 values.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem kid_adj_parents (x x' : Site) (b b' : Bool) (h : cc (step x' b') = cc (step x b) + 1) :
    cc x' - cc x = 1025 + (((b'.toNat : ℕ) : ZMod 2049) - ((b.toNat : ℕ) : ZMod 2049)) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [cc_step, cc_step] at h
  linear_combination 1025 * h - (cc x' - cc x - ((b'.toNat : ℕ) : ZMod 2049) + ((b.toNat : ℕ) : ZMod 2049)) * h0

theorem kids_adj_parents {S : Finset Site} {z z' : Site} (hz : z ∈ kids S) (hz' : z' ∈ kids S) (h : cc z' = cc z + 1) :
    ∃ x ∈ S, ∃ x' ∈ S, cc x' - cc x = 1024 ∨ cc x' - cc x = 1025 ∨ cc x' - cc x = 1026 := by
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids S z).1 hz
  obtain ⟨x', hx', b', rfl⟩ := (mem_kids S z').1 hz'
  refine ⟨x, hx, x', hx', ?_⟩
  have h1 := kid_adj_parents x x' b b' h
  cases b <;> cases b' <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at h1 <;>
    first
      | exact Or.inl (by linear_combination h1)
      | exact Or.inr (Or.inl (by linear_combination h1))
      | exact Or.inr (Or.inr (by linear_combination h1))

#print axioms kid_adj_parents
#print axioms kids_adj_parents

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
