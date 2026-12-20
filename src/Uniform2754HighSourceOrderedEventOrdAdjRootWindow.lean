import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
A kid adjacent (in plain `cc`) to a root kid comes from a parent in the PARENT-level window (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names; imports only OrdChainCoord (`cc`, `cc_step`) and SetRec (`kids`, `mem_kids`), both integrated.
`adj_root_parent_window` : let `r = step p b` be a root kid (`cc r = 2 * cc p - 2 b`), `z` a kid of `S` with `cc z = cc r + e`, `e = 1` or `e = -1`.
Then some parent `x in S` of `z` has `cc x - cc p` in `1023 .. 1026`, i.e. `cc x in p + 1023..1026`: the parent-level window `A_s`
(so `S` meets `A_s` and `xiW = Xi`).  `p` and `b` are arbitrary, no concrete root kid values are used.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem adj_root_parent_window {S : Finset Site} (p : Site) (b : Bool) {z : Site} (hz : z ∈ kids S)
    (e : ZMod 2049) (he : e = 1 ∨ e = -1) (h : cc z = cc (step p b) + e) :
    ∃ x ∈ S, cc x - cc p = 1023 ∨ cc x - cc p = 1024 ∨ cc x - cc p = 1025 ∨ cc x - cc p = 1026 := by
  obtain ⟨x, hx, b', rfl⟩ := (mem_kids S z).1 hz
  refine ⟨x, hx, ?_⟩
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [cc_step, cc_step] at h
  have key : cc x - cc p = ((b'.toNat : ℕ) : ZMod 2049) - ((b.toNat : ℕ) : ZMod 2049) + 1025 * e := by
    linear_combination 1025 * h - (cc x - cc p - ((b'.toNat : ℕ) : ZMod 2049) + ((b.toNat : ℕ) : ZMod 2049)) * h0
  rw [key]
  rcases he with rfl | rfl <;> cases b <;> cases b' <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;> decide +kernel

#print axioms adj_root_parent_window

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
