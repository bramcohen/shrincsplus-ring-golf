import Uniform2752InteriorBandSieveSetsIndex

/-!
The entries of one column from the literal per-column lists.

`entriesL c` builds the entries of column `c` from the pairs `(set, profile)`
in the `c`-th list of every piece, with `deleteA` and `feeOfA` at `arcsL`.
`entries_cols` says it has the members of `entriesAt c`, and `extra_cols`
turns the reference `extraRef` into a sum over a table checked against it.
-/

namespace Uniform2752InteriorBandSieveColumns
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveShortData
open Uniform2752InteriorBandSieveProfileA Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveSetsData
open Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup

/-- The pairs of column `c`. -/
noncomputable def pairsAt (c : Nat) : List (List Nat × Profile) := pieces.flatMap fun x => x.2.getD c []

/-- The entries of column `c`, as `entries` builds them. -/
noncomputable def entriesL (c : Nat) : List (BinKey × Profile) :=
  ((pairsAt c).filter fun x => !(x.2.1 == 3 && x.2.2.1 == 0)).flatMap fun x =>
    (deleteA arcsL x.1).map fun r => ((r.1, r.2.1, r.2.2, c, feeOfA arcsL x.1), x.2)

theorem slOf_big (j : Nat) (h : 24 ≤ j) : slOf j = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 24 := ⟨j - 24, by omega⟩
  rfl

theorem mem_short (p : List Nat) : p ∈ shortSets ↔ ∃ x ∈ pieces, p ∈ x.1 := by
  have e : p ∈ (List.range' 0 24).flatMap slOf ↔ ∃ x ∈ pieces, p ∈ x.1 := by
    rw [slOf_pieces, List.mem_flatMap]
  rw [← e, shortSets_lit, List.mem_flatMap, List.mem_flatMap]
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨j, ⟨_, hj⟩, hp⟩
    by_cases h : 24 ≤ j
    · rw [slOf_big j h] at hp
      exact absurd hp List.not_mem_nil
    · exact ⟨j, ⟨by omega, by omega⟩, hp⟩
  · rintro ⟨j, ⟨_, hj⟩, hp⟩
    exact ⟨j, ⟨by omega, by unfold NA; omega⟩, hp⟩

theorem mem_pairs (c : Nat) (x : List Nat × Profile) :
    x ∈ pairsAt c ↔ x.1 ∈ shortSets ∧ colOf x.1 = c ∧ x.2 = profile x.1 := by
  unfold pairsAt
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨h1, h2, h3⟩ := (interleave_sound _ _ y.1 y.2 (pieces_ok y hy)).1 c x hx
    refine ⟨(mem_short _).mpr ⟨y, hy, h1⟩, ?_, ?_⟩
    · rw [colOf_eq, arcs_eq]; exact h2
    · rw [profile_eq, arcs_eq]; exact h3
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, hy, hp⟩ := (mem_short _).mp h1
    have := (interleave_sound _ _ y.1 y.2 (pieces_ok y hy)).2 x.1 hp
    refine ⟨y, hy, ?_⟩
    have ec : colOfA arcsL x.1 = c := by rw [← arcs_eq, ← colOf_eq]; exact h2
    have ep : profileA arcsL x.1 = x.2 := by rw [← arcs_eq, ← profile_eq]; exact h3.symm
    rw [ec, ep] at this
    exact this

theorem entries_cols (c : Nat) (e : BinKey × Profile) : e ∈ entriesAt c ↔ e ∈ entriesL c := by
  unfold entriesAt entriesL entries
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨p, ⟨hp, hx⟩, r, hr, rfl⟩, hc⟩
    refine ⟨(p, profile p), ⟨(mem_pairs c _).mpr ⟨hp, hc, rfl⟩, ?_⟩, r, ?_, ?_⟩
    · simpa [profile] using hx
    · rw [← arcs_eq, ← delete_eq]; exact hr
    · simp only at hc
      rw [← arcs_eq, ← feeOf_eq, hc]
  · rintro ⟨x, ⟨hxm, hx⟩, r, hr, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (mem_pairs c x).mp hxm
    refine ⟨⟨x.1, ⟨h1, ?_⟩, r, ?_, ?_⟩, rfl⟩
    · rw [h3] at hx; simpa [profile] using hx
    · rw [delete_eq, arcs_eq]; exact hr
    · rw [feeOf_eq, arcs_eq, h2, h3]

theorem extra_cols (enc : BinKey → Nat) (n m col : Nat) (T : List (Nat × BinKey × List Profile))
    (hw : walk (coded enc n (entriesL col)) (msortF m T) = true) (hi : incr ((msortF m T).map (·.1)) = true)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col = (T.map fun row => G q r caps i h row.2.1 row.2.2).sum := by
  rw [extra_split, keys_congr _ _ (entries_cols col) _ fun k P P' => G_congr q r caps i h k P P']
  exact group_sum enc n m _ T hw hi _ (G_congr q r caps i h)

/-! ## Tables by group -/

/-- The weight of group `g` at a point: the `G` of any key of the group, without
the key's `fee · mult`. -/
def Mg (q r : Nat) (caps : List Nat) (i h : Nat) (len : Nat) (P : List Profile) : Nat :=
  if len == i then
    (if i ≤ h then (mxOf q r i (dedup (P.map fun x => (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1)))).getD (h - i) 0
      else 0)
  else 0

theorem G_Mg (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P : List Profile) :
    G q r caps i h k P = k.2.2.2.2 * k.2.2.1 * Mg q r caps i h k.2.1.length P := by
  unfold G Mg
  by_cases h1 : (k.2.1.length == i) = true
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : i ≤ h
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, Nat.mul_zero]
  · rw [if_neg h1, if_neg h1, Nat.mul_zero]

/-- A column table: rows `(code, key, group)` sorted by group, the group's
profiles `gP g` and key length `gL g`, and the weights `W` of the groups.
Checked: the walk against the column's entries, increasing codes, the key
lengths, and the weights. Then the column's `extraRef` is the weighted sum of
the groups, at every point. -/
theorem extra_groups (enc : BinKey → Nat) (n m col : Nat) (gP : Nat → List Profile) (gL : Nat → Nat)
    (T : List (Nat × BinKey × Nat)) (W : List (Nat × Nat))
    (hw : walk (coded enc n (entriesL col)) (msortF m (T.map fun r => (r.1, r.2.1, gP r.2.2))) = true)
    (hi : incr ((msortF m (T.map fun r => (r.1, r.2.1, gP r.2.2))).map (·.1)) = true)
    (hl : T.all (fun r => r.2.1.2.1.length == gL r.2.2) = true)
    (hW : wcheck T W = true)
    (q r : Nat) (caps : List Nat) (i h : Nat) :
    extraRef q r caps i h col = (W.map fun gw => gw.2 * Mg q r caps i h (gL gw.1) (gP gw.1)).sum := by
  rw [extra_cols enc n m col _ hw hi, ← wcheck_sum (fun g => Mg q r caps i h (gL g) (gP g)) W T hW, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  have hlen : row.2.1.2.1.length = gL row.2.2 := by
    have := List.all_eq_true.mp hl row hrow
    simpa using this
  simp only [Function.comp, G_Mg, hlen]


/-- The sort code of a key within a column. -/
def encK (k : BinKey) : Nat :=
  ((k.1.foldl (fun a j => a * 128 + j + 1) 0) * 2 ^ 12 + k.2.1.foldl (fun a j => a * 8 + j + 1) 0) * 2 ^ 43 +
    k.2.2.1 * 2 ^ 17 + k.2.2.2.2

/-- A column table from rows `(rest, ages, mult, fee, group)`. -/
def tab (c : Nat) (R : List (List Nat × List Nat × Nat × Nat × Nat)) : List (Nat × BinKey × Nat) :=
  R.map fun r => ((encK (r.1, r.2.1, r.2.2.1, c, r.2.2.2.1)), (r.1, r.2.1, r.2.2.1, c, r.2.2.2.1), r.2.2.2.2)

end Uniform2752InteriorBandSieveColumns
