import Uniform2754HighSourceOrderedEventOrdFreeChain
/-!
Two-pin type free runs: the base step of the induction (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`free_pair_two_pairs` : if the pins `Q s` are paired (`z ∈ Q s → sh z ∈ Q s`) and an antipodal pair `y, sh y` has both sites among the kids of `Q s`
(neither orphan, parents not roots), then there are parents `p, p' ∈ Q s` with `AntiOff p p'`, `step p b = y`, `step p' b' = sh y`, and both antipodes
`sh p, sh p'` are pinned too: TWO antipodal pairs `{p, sh p}`, `{p', sh p'}` of `Q s` at relative offset 512, 1536 or 1537.
`antiOff_not_same_block` : two sites with `AntiOff p p'` cannot lie in one block `w + [0, 510]` of `ZMod 2049`; for ancestors at depth `k <= 8` (blocks of size
`< 3 * 2^k <= 511`, with the `+1` slack of the antipode shift) this is what makes the ancestors of `p` and of `p'` disjoint, i.e. the `2^D` leaves of the free tree.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem free_pair_two_pairs {Q : ℕ → Finset Site} {s : ℕ} (hQ : ∀ z ∈ Q s, sh z ∈ Q s) {y : Site}
    (hy : y ∈ kids (Q s)) (hy' : sh y ∈ kids (Q s)) :
    ∃ p ∈ Q s, ∃ p' ∈ Q s, AntiOff p p' ∧ sh p ∈ Q s ∧ sh p' ∈ Q s ∧
      ∃ b b' : Bool, step p b = y ∧ step p' b' = sh y := by
  obtain ⟨p, hp, b, hb⟩ := (mem_kids _ _).1 hy
  obtain ⟨p', hp', b', hb'⟩ := (mem_kids _ _).1 hy'
  refine ⟨p, hp, p', hp', ?_, hQ p hp, hQ p' hp', b, b', hb, hb'⟩
  have hstep : step p' b' = sh (step p b) := by rw [hb, hb']
  rcases antipodal_parent_offsets p p' b b' hstep with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem antiOff_not_same_block {p p' : Site} (h : AntiOff p p') {w : ZMod 2049} {i j : ℕ}
    (hi : i ≤ 510) (hj : j ≤ 510) (e1 : zc p = w + (i : ZMod 2049)) (e2 : zc p' = w + (j : ZMod 2049)) :
    False := by
  rcases antiOff_zc h with hr | hr | hr
  · have key : ((((j : ℤ) - i - 512 : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination hr - e2 + e1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    omega
  · have key : ((((j : ℤ) - i - 1537 : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination hr - e2 + e1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    omega
  · have key : ((((j : ℤ) - i - 1536 : ℤ)) : ZMod 2049) = 0 := by
      push_cast
      linear_combination hr - e2 + e1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
    omega

#print axioms free_pair_two_pairs
#print axioms antiOff_not_same_block
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
