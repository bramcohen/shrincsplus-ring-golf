import Alias29Cycles
import Uniform2752JoinTails
import Uniform2752SignerShapes

/-! Statement and proofs; built by the lead before landing.

Child-width profiles of the 2,752 signer trees, next to `Alias29.Cycles.profiles`.

**(a) Which tree is profile row `t`?** Row `t` is the lower tree `t` (data layer `t + 1` for
`t < 3`). Evidence from the users:
* `Alias29.Images.FieldTree.Sr.htShape l` builds `shape l ..`, whose joins use `mTop l` at depth 0
  and `mCap l d` below, with `l` the tree number.
* `Alias29.Cycles.hs` uses `tree 0`, `tree 1`, `tree 2` with the offers
  `898520 + 1064219 + 1328199`, i.e. the three lower trees in this order.
* `Alias29SrAll.Chk q ..` checks a join of width `n` at depth `d` (not the root) with
  `n = mCap q d`, for the tree number `q`.
* `Alias29SrAll.rows_par` says `mCap (min k 4) d = tN k d 2` for `1 ≤ d`: `mCap` is a table of the
  machine image, `tN` being the image tables. Changing `profiles` therefore also changes the image
  tables `tN` (and the words `msWords`); this module changes no image table.

**(b) Depth shift, exactly as read.** `mCap t d := (profiles.getD t []).getD (d - 1) 1`, so the
join at depth `d ≥ 1` carries `mCap t d = profiles[t][d - 1] = cap t (d - 1)`
(`Alias29Fees.shape` has `.node b (Cycles.cap i (d - 1)) ..`). In `Alias29.Cycles`,
`hardLevel i d` at level `d` charges `cap i (d - 1)`, while `entry i d` at level `d` charges
`cap i d`. Hence `profiles2752` row `t` lists the widths at depths `1 .. 8`, and
`mCap2752 t d = (JoinTails.widths t).get d` for `1 ≤ d ≤ 8`.

Rows 3 and 4 are identical to `Alias29.Cycles.profiles` (7183, 1492, 543, 274, 134, 115, 112 and
6839, 1965, 1096, 157, 76).

The per-level size check, the entry and bucket sums and the cycle charges of `Alias29.Cycles` are
restated for the new caps. The entry sum of tree 1 exceeds its limit
(`entry2752_one_fails`). -/

set_option autoImplicit false

namespace Uniform2752.Profiles

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr

/-- Widths at depths `1 .. 8` for rows `0 .. 2`; rows `3`, `4` are those of `Alias29.Cycles`. -/
def profiles2752 : List (List Nat) :=
  [[10611,2430,1214,448,293,129,74,64],[9270,2283,1185,627,344,140,81,69],
   [10988,2482,1237,458,293,135,105,64],[7183,1492,543,274,134,115,112],
   [6839,1965,1096,157,76]]

/-- `Alias29.Cycles.cap` with the new rows. -/
def cap2752 (i d : Nat) : Nat := (profiles2752.getD (min 4 i) []).getD d 0

/-- `Alias29.Images.FieldTree.Sr.mCap` with the new rows. -/
def mCap2752 (t d : Nat) : Nat := (profiles2752.getD t []).getD (d - 1) 1

/-! ### (2) Agreement with the certificate widths -/

theorem mCap2752_eq_widths_fin :
    ∀ i : Fin 3, ∀ d : Fin 9, 1 ≤ d.val →
      mCap2752 i.val d.val = (Uniform2752.JoinTails.widths i).get d := by
  decide +kernel

theorem mCap2752_eq_widths :
    ∀ i : Fin 3, ∀ d : Nat, 1 ≤ d → ∀ hd : d ≤ 8,
      mCap2752 i.val d = (Uniform2752.JoinTails.widths i).get ⟨d, by omega⟩ :=
  fun i d h1 hd => mCap2752_eq_widths_fin i ⟨d, by omega⟩ h1

/-! ### (3) Per-level size check -/

def sizeOK2752 (i : Nat) : Bool :=
  decide (cap2752 i 0 ≤ 11264) &&
    ((List.range (Alias29.Cycles.h i - 2)).all fun j => decide (cap2752 i (j + 1) * 2 ≤ 6144))

theorem sizeOK2752_all : ∀ i : Fin 3, sizeOK2752 i.val = true := by decide +kernel

theorem sizeOK2752_prop : ∀ i : Fin 3,
    cap2752 i.val 0 ≤ 11264 ∧
      ∀ j, j < Alias29.Cycles.h i.val - 2 → cap2752 i.val (j + 1) * 2 ≤ 6144 := by
  decide +kernel

/-! ### (4) Entry and bucket sums -/

def levels2752 (i : Nat) (f : Nat → Nat → Nat) : Nat := ((List.range (Alias29.Cycles.h i)).map (f i)).sum

def entry2752 (i d : Nat) : Nat :=
  2 ^ (d + 1) * 24 *
    (if d + 1 = Alias29.Cycles.h i then Alias29.Cycles.nonce i
      else max (Alias29.Cycles.nonce i) (2 * cap2752 i d))

theorem levels2752_eq (i : Nat) (f : Nat → Nat → Nat) :
    levels2752 i f = Alias29.Cycles.levels i f := rfl

/-- The bucket sizes do not depend on the caps. -/
theorem levels2752_bucket (i : Nat) :
    levels2752 i Alias29.Cycles.bucket = Alias29.Cycles.levels i Alias29.Cycles.bucket := rfl

theorem bucket_zero : levels2752 0 Alias29.Cycles.bucket = 250880 := by decide +kernel
theorem bucket_one : levels2752 1 Alias29.Cycles.bucket = 287744 := by decide +kernel
theorem bucket_two : levels2752 2 Alias29.Cycles.bucket = 267264 := by decide +kernel

theorem bucket_le : ∀ i : Fin 3,
    levels2752 i.val Alias29.Cycles.bucket ≤ 0xdd3000 - 0x5b8000 := by decide +kernel

/-- Old values. -/
theorem entry_old_zero : Alias29.Cycles.levels 0 Alias29.Cycles.entry = 2979648 := by decide +kernel
theorem entry_old_one : Alias29.Cycles.levels 1 Alias29.Cycles.entry = 3788352 := by decide +kernel
theorem entry_old_two : Alias29.Cycles.levels 2 Alias29.Cycles.entry = 3508800 := by decide +kernel

/-- New values. -/
theorem entry2752_zero : levels2752 0 entry2752 = 3657888 := by decide +kernel
theorem entry2752_one : levels2752 1 entry2752 = 4679424 := by decide +kernel
theorem entry2752_two : levels2752 2 entry2752 = 3929472 := by decide +kernel

theorem entry2752_zero_le : levels2752 0 entry2752 ≤ 0x58c000 - 0x190000 := by decide +kernel
theorem entry2752_two_le : levels2752 2 entry2752 ≤ 0x58c000 - 0x190000 := by decide +kernel

/-- Tree 1 fails the entry limit `4177920` by `501504`. -/
theorem entry2752_one_fails : 0x58c000 - 0x190000 < levels2752 1 entry2752 := by decide +kernel

theorem entry2752_one_excess : levels2752 1 entry2752 - (0x58c000 - 0x190000) = 501504 := by
  decide +kernel

/-! ### (5) Cycle charge -/

def hardLevel2752 (i d : Nat) : Nat :=
  if d = 0 then 0 else Alias29.Cycles.count i d * 2 * cap2752 i (d - 1)

def hard2752 (i : Nat) : Nat :=
  Alias29.Cycles.tips i * Alias29.Cycles.nonce i + levels2752 i hardLevel2752

theorem hardLevel_old_zero : Alias29.Cycles.levels 0 Alias29.Cycles.hardLevel = 121592 := by decide +kernel
theorem hardLevel_old_one : Alias29.Cycles.levels 1 Alias29.Cycles.hardLevel = 151224 := by decide +kernel
theorem hardLevel_old_two : Alias29.Cycles.levels 2 Alias29.Cycles.hardLevel = 143640 := by decide +kernel

theorem hardLevel2752_zero : levels2752 0 hardLevel2752 = 149852 := by decide +kernel
theorem hardLevel2752_one : levels2752 1 hardLevel2752 = 188160 := by decide +kernel
theorem hardLevel2752_two : levels2752 2 hardLevel2752 = 161168 := by decide +kernel

theorem hard_old : (List.range 3).map Alias29.Cycles.hard = [124152, 155688, 146200] := by
  decide +kernel

theorem hard2752_values : (List.range 3).map hard2752 = [152412, 192624, 163728] := by
  decide +kernel

/-- Sums of the three lower trees' level charges. -/
theorem hardLevel_sum_old :
    Alias29.Cycles.levels 0 Alias29.Cycles.hardLevel + Alias29.Cycles.levels 1 Alias29.Cycles.hardLevel
      + Alias29.Cycles.levels 2 Alias29.Cycles.hardLevel = 416456 := by decide +kernel

theorem hardLevel_sum_new :
    levels2752 0 hardLevel2752 + levels2752 1 hardLevel2752 + levels2752 2 hardLevel2752 = 499180 := by
  decide +kernel

/-- Sums of the `hard` totals. -/
theorem hard_sum_old :
    Alias29.Cycles.hard 0 + Alias29.Cycles.hard 1 + Alias29.Cycles.hard 2 = 426040 := by decide +kernel

theorem hard_sum_new : hard2752 0 + hard2752 1 + hard2752 2 = 508764 := by decide +kernel

/-! ### (6) Shapes with the new caps -/

/-- `Uniform2752.SignerShapes.shape2752` with `mCap2752` in place of `mCap`. -/
def shape2752P (t nd : ℕ) : ℕ → ℕ → ℕ → Tr
  | 0, _, _ => .tip (mNonce t)
  | m + 1, d, i =>
    if m = 0 ∧ nd ≤ 2 * i then .tip (mNonce t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then mBitTip t else mBit t (d + 1))
      (if d = 0 then Uniform2752.SignerShapes.mTop2752 t else mCap2752 t d)
      (shape2752P t nd m (d + 1) (2 * i)) (shape2752P t nd m (d + 1) (2 * i + 1))

def htShape2752P (l : ℕ) : Tr :=
  shape2752P l (Alias29.Images.Tree.htDeep l / 2) (Alias29.Images.Tree.htHeight l - 1) 0 0

def ftsShape2752P (uLog : ℕ) : Tr := shape2752P 4 (2 ^ uLog) uLog 0 0

theorem shape2752P_root_join (t nd m : ℕ) (hm : m ≠ 0 ∨ 0 < nd) :
    ∃ (b : ℕ) (tl tr' : Tr),
      shape2752P t nd (m + 1) 0 0 = Tr.join b (Uniform2752.SignerShapes.mTop2752 t) tl tr' := by
  have h : ¬ (m = 0 ∧ nd ≤ 2 * 0) := fun h => by rcases hm with hm | hm <;> omega
  rw [shape2752P, if_neg h, if_pos rfl]
  exact ⟨_, _, _, rfl⟩

theorem shape2752P_offers (t nd m L : ℕ) (hm : m ≠ 0 ∨ 0 < nd)
    (hw : Uniform2752.SignerShapes.mTop2752 t = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (shape2752P t nd (m + 1) 0 0) := by
  rcases shape2752P_root_join t nd m hm with ⟨b, tl, tr', e⟩
  exact ⟨b, tl, tr', by rw [e, hw]⟩

theorem htShape2752P_offers (l L : ℕ)
    (hw : Uniform2752.SignerShapes.mTop2752 l = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (htShape2752P l) := by
  rcases Uniform2752.OffersTree.htHeight_succ l with ⟨m, hm, e⟩
  unfold htShape2752P
  rw [e]
  exact shape2752P_offers l (Alias29.Images.Tree.htDeep l / 2) m L (Or.inl hm) hw

theorem htShape2752P_zero : Uniform2752.Loop2752.OffersCount 1 (htShape2752P 0) :=
  htShape2752P_offers 0 1 rfl

theorem htShape2752P_one : Uniform2752.Loop2752.OffersCount 2 (htShape2752P 1) :=
  htShape2752P_offers 1 2 rfl

theorem htShape2752P_two : Uniform2752.Loop2752.OffersCount 3 (htShape2752P 2) :=
  htShape2752P_offers 2 3 rfl

theorem fts2752P_offers (k : ℕ) :
    Uniform2752.Loop2752.OffersCount 0 (ftsShape2752P (k + 1)) := by
  unfold ftsShape2752P
  exact shape2752P_offers 4 (2 ^ (k + 1)) k 0 (Or.inr (by positivity)) rfl

#print axioms mCap2752_eq_widths
#print axioms sizeOK2752_prop
#print axioms bucket_le
#print axioms entry2752_zero
#print axioms entry2752_one
#print axioms entry2752_two
#print axioms entry2752_one_fails
#print axioms hardLevel2752_zero
#print axioms hardLevel2752_one
#print axioms hardLevel2752_two
#print axioms hard2752_values
#print axioms hardLevel_sum_new
#print axioms hard_sum_new
#print axioms htShape2752P_zero
#print axioms htShape2752P_one
#print axioms htShape2752P_two
#print axioms fts2752P_offers
end Uniform2752.Profiles
