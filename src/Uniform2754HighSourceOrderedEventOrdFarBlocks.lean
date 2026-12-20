import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
A cut site far from a union of intervals, counted by blocks (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdChainCoord only (stand-alone from OrdFarSite).

The heavy set is a union of `m` intervals `{a + i | i < l}`, given as a list of `(start, length)`.  A site `c` is BAD when some `c + j - 3`
(`j < 7`) lies in an interval; the bad `c` of the block `(a, l)` are `a - 3 + i` with `i < l + 6`, so a block kills at most `l + 6` cut
sites.  Hence `sum (l + 6) < 2049` leaves a good `c`.  This is a bit stronger than the count `|H| + 7 m <= 2049` (which implies it).
* `exists_far_site_of_blocks` : the statement with `sum (l + 6) < 2049`.
* `exists_far_site_of_blocks'` : the form `sum l + 7 * m <= 2049` (here `m = blocks.length`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

/-- the cut sites killed by a list of blocks -/
def badSet : List (ZMod 2049 × ℕ) → Finset (ZMod 2049)
  | [] => ∅
  | (a, l) :: r => (Finset.range (l + 6)).image (fun i : ℕ => a - 3 + (i : ZMod 2049)) ∪ badSet r

theorem badSet_card (blocks : List (ZMod 2049 × ℕ)) :
    (badSet blocks).card ≤ (blocks.map fun p => p.2 + 6).sum := by
  induction blocks with
  | nil => simp [badSet]
  | cons p r ih =>
    obtain ⟨a, l⟩ := p
    simp only [badSet, List.map_cons, List.sum_cons]
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : ((Finset.range (l + 6)).image (fun i : ℕ => a - 3 + (i : ZMod 2049))).card ≤ l + 6 := by
      have := Finset.card_image_le (s := Finset.range (l + 6)) (f := fun i : ℕ => a - 3 + (i : ZMod 2049))
      simpa using this
    omega

theorem mem_badSet_of (blocks : List (ZMod 2049 × ℕ)) (c : ZMod 2049) (p : ZMod 2049 × ℕ) (hp : p ∈ blocks)
    (i : ℕ) (hi : i < p.2) (j : ℕ) (hj : j < 7) (h : c + (j : ZMod 2049) - 3 = p.1 + (i : ZMod 2049)) :
    c ∈ badSet blocks := by
  induction blocks with
  | nil => exact absurd hp (by simp)
  | cons q r ih =>
    obtain ⟨a, l⟩ := q
    simp only [badSet, Finset.mem_union]
    rcases List.mem_cons.1 hp with rfl | hr
    · left
      rw [Finset.mem_image]
      refine ⟨i + 6 - j, Finset.mem_range.2 (by simp at hi; omega), ?_⟩
      rw [Nat.cast_sub (by omega)]
      push_cast
      linear_combination -h
    · right
      exact ih hr

theorem exists_far_site_of_blocks (blocks : List (ZMod 2049 × ℕ))
    (hb : (blocks.map fun p => p.2 + 6).sum < 2049) :
    ∃ c : ZMod 2049, ∀ p ∈ blocks, ∀ i : ℕ, i < p.2 → ∀ j : ℕ, j < 7 →
      c + (j : ZMod 2049) - 3 ≠ p.1 + (i : ZMod 2049) := by
  have hlt : (badSet blocks).card < (Finset.univ : Finset (ZMod 2049)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt (badSet_card blocks) hb
  obtain ⟨c, _, hc⟩ : ∃ e ∈ (Finset.univ : Finset (ZMod 2049)), e ∉ badSet blocks := by
    first
    | exact Finset.exists_mem_notMem_of_card_lt_card hlt
    | exact Finset.exists_mem_not_mem_of_card_lt_card hlt
  exact ⟨c, fun p hp i hi j hj h => hc (mem_badSet_of blocks c p hp i hi j hj h)⟩

theorem sum_add_six (blocks : List (ZMod 2049 × ℕ)) :
    (blocks.map fun p => p.2 + 6).sum = (blocks.map fun p => p.2).sum + 6 * blocks.length := by
  induction blocks with
  | nil => simp
  | cons p r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem exists_far_site_of_blocks' (blocks : List (ZMod 2049 × ℕ))
    (hb : (blocks.map fun p => p.2).sum + 7 * blocks.length ≤ 2049) (hne : blocks ≠ []) :
    ∃ c : ZMod 2049, ∀ p ∈ blocks, ∀ i : ℕ, i < p.2 → ∀ j : ℕ, j < 7 →
      c + (j : ZMod 2049) - 3 ≠ p.1 + (i : ZMod 2049) := by
  refine exists_far_site_of_blocks blocks ?_
  rw [sum_add_six]
  have : 0 < blocks.length := List.length_pos_iff.2 hne
  omega

#print axioms badSet_card
#print axioms mem_badSet_of
#print axioms exists_far_site_of_blocks
#print axioms sum_add_six
#print axioms exists_far_site_of_blocks'
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
