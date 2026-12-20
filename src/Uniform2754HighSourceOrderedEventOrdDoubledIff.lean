import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
When is a root kid also a kid of `S` (a DOUBLED root kid)?.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports OrdChainCoord and SetRec only.
The root kids of the parent `p` are `step p false` (`cc = 2 cc p`) and `step p true` (`cc = 2 cc p - 2`).  Stated on `cc` values (no injectivity of `cc` needed):
* `doubled_false_iff` : some kid of `S` has the cc of `step p false` iff `S` has a parent `x` with `cc x = cc p` or `cc x = cc p + 1`,
* `doubled_true_iff`  : some kid of `S` has the cc of `step p true`  iff `S` has a parent `x` with `cc x = cc p` or `cc x = cc p - 1`.
So a doubled root kid needs a parent of `S` within distance 1 of `p` in cc (the parent itself or its neighbour), one run only: the Lean form of 'a doubled root kid needs at least one run'.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem doubled_false_iff (S : Finset Site) (p : Site) :
    (∃ z ∈ kids S, cc z = cc (step p false)) ↔ ∃ x ∈ S, cc x = cc p ∨ cc x = cc p + 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hx, b', rfl⟩ := (mem_kids S z).1 hz
    refine ⟨x, hx, ?_⟩
    rw [cc_step, cc_step] at h
    have key : cc x - cc p = ((b'.toNat : ℕ) : ZMod 2049) := by
      simp only [Bool.toNat_false, Nat.cast_zero] at h
      linear_combination 1025 * h - (cc x - cc p - ((b'.toNat : ℕ) : ZMod 2049)) * h0
    cases b'
    · left
      simp only [Bool.toNat_false, Nat.cast_zero] at key
      linear_combination key
    · right
      simp only [Bool.toNat_true, Nat.cast_one] at key
      linear_combination key
  · rintro ⟨x, hx, h | h⟩
    · exact ⟨step x false, (mem_kids S _).2 ⟨x, hx, false, rfl⟩, by rw [cc_step, cc_step, h]⟩
    · refine ⟨step x true, (mem_kids S _).2 ⟨x, hx, true, rfl⟩, ?_⟩
      rw [cc_step, cc_step, h]
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
      ring

theorem doubled_true_iff (S : Finset Site) (p : Site) :
    (∃ z ∈ kids S, cc z = cc (step p true)) ↔ ∃ x ∈ S, cc x = cc p ∨ cc x = cc p - 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hx, b', rfl⟩ := (mem_kids S z).1 hz
    refine ⟨x, hx, ?_⟩
    rw [cc_step, cc_step] at h
    simp only [Bool.toNat_true, Nat.cast_one] at h
    have key : cc x - cc p = ((b'.toNat : ℕ) : ZMod 2049) - 1 := by
      linear_combination 1025 * h - (cc x - cc p - ((b'.toNat : ℕ) : ZMod 2049) + 1) * h0
    cases b'
    · right
      simp only [Bool.toNat_false, Nat.cast_zero] at key
      linear_combination key
    · left
      simp only [Bool.toNat_true, Nat.cast_one] at key
      linear_combination key
  · rintro ⟨x, hx, h | h⟩
    · refine ⟨step x true, (mem_kids S _).2 ⟨x, hx, true, rfl⟩, ?_⟩
      rw [cc_step, cc_step, h]
    · refine ⟨step x false, (mem_kids S _).2 ⟨x, hx, false, rfl⟩, ?_⟩
      rw [cc_step, cc_step, h]
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
      ring

#print axioms doubled_false_iff
#print axioms doubled_true_iff

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
