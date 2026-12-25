import Alias29DpRows
import Alias29JointBijection
import Uniform2752SignerTables

/-! Statement and proofs; built by the lead before landing.

Start-table counts of the 2,752 signer, with no new table.

* `cntW_eq_ways`: the closed recursion `cntW` of the DP tables is the census count
  `Uniform2752.Rank.ways` of a box of equal widths.
* `cntFirst w0 w k s`: the count of `k`-digit lists whose first digit has width `w0` and the
  others width `w`; `cntFirst_add` / `cntFirst_43_11_eq` express the layer 3 left half (first digit
  42, ten more of 43) through rows 10 and 11 of the width-43 table.
* `DpInMem_mono`: a table filled up to `V2` is filled up to every `V1 <= V2`.
* The side conditions of `Alias29.Images.Dp.build_run` at (43, 397) and (54, 434).
* `N_HTX` and `htW` against the census at layers 0, 1.
* `unrankWots3`, `Unrank3Spec`: the layer 3 decoder, stated, not proved. -/

set_option autoImplicit false

namespace Uniform2752.StartCounts

/-! ### Closed recursion against the census count -/

theorem cntW_succ (w k s : ℕ) :
    Alias29.Images.Dp.cntW w (k + 1) s =
      ∑ d ∈ Finset.range w, if d ≤ s then Alias29.Images.Dp.cntW w k (s - d) else 0 := by
  rw [Alias29.Images.Dp.cntW]

theorem cntW_eq_ways (w : ℕ) :
    ∀ (k s : ℕ), Alias29.Images.Dp.cntW w k s = Uniform2752.Rank.ways (fun _ : Fin k => w) s
  | 0, s => by
    rw [Uniform2752.Rank.ways_eq]
    by_cases hs : s = 0
    · subst hs
      rw [Alias29.Images.Dp.cntW, if_pos rfl]
      symm
      rw [Finset.card_eq_one]
      refine ⟨fun i => i.elim0, ?_⟩
      ext d
      rw [Finset.mem_singleton, Uniform2752.Rank.mem_words]
      constructor
      · intro _
        funext i
        exact i.elim0
      · intro _
        exact ⟨fun i => i.elim0, by simp⟩
    · rw [Alias29.Images.Dp.cntW, if_neg hs]
      symm
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
      obtain ⟨-, h⟩ := Uniform2752.Rank.mem_words.1 hd
      simp at h
      omega
  | k + 1, s => by
    rw [Uniform2752.Rank.ways_eq, Uniform2752.Rank.by_digit, cntW_succ]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Uniform2752.Rank.digitBlock]
    split_ifs with h
    · exact cntW_eq_ways w k (s - d)
    · rfl

/-! ### The first digit of width 42 -/

/-- `k`-digit lists of sum `s` whose first digit is below `w0` and whose other digits are below
`w`. -/
def cntFirst (w0 w k s : ℕ) : ℕ :=
  ∑ d ∈ Finset.range w0, if d ≤ s then Alias29.Images.Dp.cntW w (k - 1) (s - d) else 0

/-- Additive form (the proved one). -/
theorem cntFirst_add (s : ℕ) :
    cntFirst 42 43 11 s + (if 42 ≤ s then Alias29.Images.Dp.cntW 43 10 (s - 42) else 0) =
      Alias29.Images.Dp.cntW 43 11 s := by
  have h : Alias29.Images.Dp.cntW 43 11 s =
      ∑ d ∈ Finset.range 43, if d ≤ s then Alias29.Images.Dp.cntW 43 10 (s - d) else 0 :=
    cntW_succ 43 10 s
  rw [h]
  unfold cntFirst
  exact (Finset.sum_range_succ
    (fun d => if d ≤ s then Alias29.Images.Dp.cntW 43 10 (s - d) else 0) 42).symm

/-- The removed term is a summand, so the subtraction is justified. -/
theorem cntFirst_sub_le (s : ℕ) :
    (if 42 ≤ s then Alias29.Images.Dp.cntW 43 10 (s - 42) else 0) ≤
      Alias29.Images.Dp.cntW 43 11 s := by
  have h := cntFirst_add s
  generalize (if 42 ≤ s then Alias29.Images.Dp.cntW 43 10 (s - 42) else 0) = c at h ⊢
  omega

/-- Subtraction form, derived from `cntFirst_add`. -/
theorem cntFirst_43_11_eq (s : ℕ) :
    cntFirst 42 43 11 s =
      Alias29.Images.Dp.cntW 43 11 s -
        (if 42 ≤ s then Alias29.Images.Dp.cntW 43 10 (s - 42) else 0) := by
  have h := cntFirst_add s
  generalize (if 42 ≤ s then Alias29.Images.Dp.cntW 43 10 (s - 42) else 0) = c at h ⊢
  omega

/-- The first digit of width 43 gives back the full count. -/
theorem cntFirst_full (w k s : ℕ) :
    cntFirst w w (k + 1) s = Alias29.Images.Dp.cntW w (k + 1) s := by
  unfold cntFirst
  rw [cntW_succ]
  rfl

/-! ### Monotone in the sum bound -/

theorem DpInMem_mono {s : _} {tbl w V1 V2 : ℕ} (h : V1 ≤ V2)
    (hd : Alias29.Images.Dp.DpInMem s tbl w V2) : Alias29.Images.Dp.DpInMem s tbl w V1 :=
  fun k hk x hx => hd k hk x (Nat.le_trans hx h)

/-! ### Side conditions of `build_run` -/

/-- Width and sum bounds, base alignment, and the cycle bound of (43, 397): 16505 cycles. -/
theorem side_43_397 :
    0 < 43 ∧ 43 ≤ 54 ∧ 397 ≤ 445 ∧ Alias29.Images.Dp.rowsCost 43 397 11 0 ≤ 20000 := by
  decide

/-- The same for (54, 434): 19625 cycles. -/
theorem side_54_434 :
    0 < 54 ∧ 54 ≤ 54 ∧ 434 ≤ 445 ∧ Alias29.Images.Dp.rowsCost 54 434 11 0 ≤ 20000 := by
  decide

theorem signer_htV_le_445 : ∀ l < 4, Uniform2752.SignerTables.htV l ≤ 445 := by
  decide

/-! ### Old constants against the census at layers 0, 1 -/

theorem N_HTX_eq_newNX {l : ℕ} (hl : l < 2) :
    Alias29.Images.FieldTree.Sr.N_HTX l = Uniform2752.CountScreen.newNX l := by
  interval_cases l <;> rfl

theorem htW_eq_width {l : ℕ} (hl : l < 2) (i : ℕ) :
    Alias29.Images.Dp.htW l = Uniform2752.SignerTables.width l i := by
  interval_cases l <;> rfl

/-! ### The layer 3 decoder: statement -/

/-- First digit below `w0`, then `k - 1` digits below `w`. -/
def unrankFirst (w0 w k s r : ℕ) : List ℕ :=
  let x := Alias29.Images.FieldTree.Sr.digFind w (k - 1) s w0 0 r
  x.1 :: Alias29.Images.FieldTree.Sr.unrankHalf w (k - 1) (s - x.1) x.2

/-- Layer 3 (sum 397, 22 digits): the left half (11 digits) counts on `cntFirst 42 43 11`, the right
half (11 digits) on `cntW 43 11`. Same shape as `Alias29.Images.FieldTree.Sr.unrankWots`. -/
def unrankWots3 (r : ℕ) : List ℕ :=
  let x := Alias29.Images.FieldTree.Sr.Bud.find
    (fun d => cntFirst 42 43 11 d * Alias29.Images.Dp.cntW 43 11 (397 - d)) 397 0 r
  let R := Alias29.Images.Dp.cntW 43 11 (397 - x.1)
  unrankFirst 42 43 11 x.1 (x.2 / R) ++
    Alias29.Images.FieldTree.Sr.unrankHalf 43 11 (397 - x.1) (x.2 % R)

/-- The words of layer 3: 22 digits, the first below 42, the others below 43, sum 397. -/
def Word3 (v : List ℕ) : Prop :=
  v.length = 22 ∧ (∀ h : 0 < v.length, v[0] < 42) ∧ (∀ d ∈ v.tail, d < 43) ∧ v.sum = 397

/-- Total number of layer 3 words by left sum. -/
def total3 : ℕ :=
  ∑ j ∈ Finset.range 398, cntFirst 42 43 11 j * Alias29.Images.Dp.cntW 43 11 (397 - j)

/-- The decoder lands in the words, for every rank below the total (statement only). -/
def Unrank3Spec : Prop := ∀ r, r < total3 → Word3 (unrankWots3 r)

#print axioms cntW_succ
#print axioms cntW_eq_ways
#print axioms cntFirst_add
#print axioms cntFirst_sub_le
#print axioms cntFirst_43_11_eq
#print axioms cntFirst_full
#print axioms DpInMem_mono
#print axioms side_43_397
#print axioms side_54_434
#print axioms signer_htV_le_445
#print axioms N_HTX_eq_newNX
#print axioms htW_eq_width

end Uniform2752.StartCounts
