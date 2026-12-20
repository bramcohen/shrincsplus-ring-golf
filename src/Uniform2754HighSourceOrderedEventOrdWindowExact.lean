import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The parent window `p + 1023 .. 1026` is exactly the set of parents with a kid adjacent to a root kid.  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names; imports only OrdChainCoord (`cc`, `cc_step`).  Converse of `adj_root_parent_window` (integrated): there it is shown that a kid adjacent to a root kid
of `p` has a parent with `cc x - cc p` in `1023 .. 1026`; here, EVERY `x` with `cc x - cc p` in `1023 .. 1026` has such a kid, so the window cannot be shrunk.
`window_exact` : `cc x - cc p` in `{1023, 1024, 1025, 1026}` gives bits `b'`, `b` with `cc (step x b') = cc (step p b) + 1` or `cc (step x b') = cc (step p b) - 1`.
Witnesses: 1023 : `(false, true)`, `-1`;  1024 : `(false, false)`, `-1`;  1025 : `(false, false)`, `+1`;  1026 : `(true, false)`, `+1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem window_exact (p x : Site)
    (hj : cc x - cc p = 1023 ∨ cc x - cc p = 1024 ∨ cc x - cc p = 1025 ∨ cc x - cc p = 1026) :
    ∃ b' b : Bool, cc (step x b') = cc (step p b) + 1 ∨ cc (step x b') = cc (step p b) - 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rcases hj with h | h | h | h
  · refine ⟨false, true, Or.inr ?_⟩
    rw [cc_step, cc_step]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    linear_combination 2 * h + h0
  · refine ⟨false, false, Or.inr ?_⟩
    rw [cc_step, cc_step]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    linear_combination 2 * h + h0
  · refine ⟨false, false, Or.inl ?_⟩
    rw [cc_step, cc_step]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    linear_combination 2 * h + h0
  · refine ⟨true, false, Or.inl ?_⟩
    rw [cc_step, cc_step]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
    linear_combination 2 * h + h0

#print axioms window_exact

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
