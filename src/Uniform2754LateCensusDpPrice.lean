import Uniform2754LateCensusDpStep
/-!
# The joint rank price of a block, and the two facts the DP needs about it

`CensusDp.stepOp` charges a price at every block close, as a parameter.  This file gives that
parameter its concrete form, `rawPrice`, and proves the two facts the cover proof needs:

* `rawPrice_perm`, that the price depends on the lanes only through the multiset of their
  eligibility masks, so a reordering of the lanes does not change it;
* `rawPrice_zero`, that a lane eligible on no date of the block is free, so the price can be read
  off the list of nonzero masks alone.

`rawPrice` is the normalized inclusion-exclusion of the reference: the required dates are the
dates any lane is eligible on, less the final date when the block ends on one, and a subset `a`
of them contributes with the sign of its parity the chance that every lane stays below the target
on `a` together with the final date.  The per-target fractions are the parameter `below`, which
`Alive.RankMask.price` supplies for the real alphabet; keeping them abstract here is what lets
these two facts be checked on their own, since neither depends on what the fractions are.

A lane eligible nowhere takes `below z 0`, the fraction of helpers below the target on no
position at all, which is one; that is the hypothesis `unit` of `rawPrice_zero`, and it is the
only thing either proof asks of `below`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace CensusDp

/-- The dates of a four-bit mask.  This is `StopCover.unpack`, repeated here so that the facts
below do not depend on w6's files. -/
def unpack (m : ℕ) : Finset (Fin 4) := Finset.univ.filter fun d => m.testBit d.val

@[simp] theorem mem_unpack {m : ℕ} {d : Fin 4} : d ∈ unpack m ↔ m.testBit d.val = true := by
  simp [unpack]

theorem unpack_and (a m : ℕ) : unpack (a &&& m) = unpack a ∩ unpack m := by
  ext d
  simp [Nat.testBit_and]

theorem unpack_or (a f : ℕ) : unpack (a ||| f) = unpack a ∪ unpack f := by
  ext d
  simp [Nat.testBit_or]

/-- Clear from `x` the bits of `fail`. -/
def clearBits (x fail : ℕ) : ℕ := Nat.bitwise (fun a b => a && !b) x fail

/-- The bit identity the cover proof reads the required dates through. -/
theorem clearBits_testBit (x fail i : ℕ) :
    (clearBits x fail).testBit i = (x.testBit i && !fail.testBit i) :=
  Nat.testBit_bitwise rfl x fail i

theorem unpack_clearBits (x fail : ℕ) : unpack (clearBits x fail) = unpack x \ unpack fail := by
  ext d
  simp [clearBits_testBit]

/-- The submasks of a mask, the index set of the inclusion-exclusion. -/
def subMasks (r : ℕ) : List ℕ := (List.range (r + 1)).filter fun a => a &&& r = a

/-- The dates some lane of the block is eligible on. -/
def coveredDates (masks : List ℕ) : ℕ := masks.foldl (· ||| ·) 0

/-- The joint rank price of one block: inclusion-exclusion over the required dates, with the
final date's own mask always imposed. -/
def rawPrice (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (masks : List ℕ) (fail : ℕ) : ℚ :=
  ((subMasks (clearBits (coveredDates masks) fail)).map fun a =>
    ((-1 : ℚ) ^ (unpack a).card) *
      ((targets.map fun z => weight z * ((masks.map fun m =>
        below z ((a ||| fail) &&& m)).prod)).sum)).sum

theorem or_right_comm (x y z : ℕ) : (x ||| y) ||| z = (x ||| z) ||| y := by
  rw [Nat.or_assoc, Nat.or_comm y z, ← Nat.or_assoc]

theorem foldl_or_testBit (i : ℕ) : ∀ (masks : List ℕ) (a : ℕ),
    (masks.foldl (· ||| ·) a).testBit i = (a.testBit i || masks.any fun m => m.testBit i)
  | [], a => by simp
  | m :: ms, a => by
    rw [List.foldl_cons, foldl_or_testBit i ms (a ||| m), Nat.testBit_or, List.any_cons,
      Bool.or_assoc]

/-- A date is required by the block exactly when some lane of it is eligible on that date. -/
theorem coveredDates_testBit (masks : List ℕ) (i : ℕ) :
    (coveredDates masks).testBit i = masks.any fun m => m.testBit i := by
  rw [coveredDates, foldl_or_testBit i masks 0, Nat.zero_testBit, Bool.false_or]

instance : RightCommutative (· ||| · : ℕ → ℕ → ℕ) := ⟨or_right_comm⟩

theorem coveredDates_perm {l l' : List ℕ} (h : l.Perm l') :
    coveredDates l = coveredDates l' :=
  h.foldl_eq 0

/-- The price depends on the lanes only through the multiset of their masks. -/
theorem rawPrice_perm (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    {masks masks' : List ℕ} (h : masks.Perm masks') (fail : ℕ) :
    rawPrice below weight targets masks fail = rawPrice below weight targets masks' fail := by
  unfold rawPrice
  rw [coveredDates_perm h]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun z _ => ?_))
  exact congrArg (weight z * ·) ((h.map _).prod_eq)

/-- A lane eligible on no date of the block is free. -/
theorem rawPrice_zero (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (unit : ∀ z, below z 0 = 1) (masks : List ℕ) (fail : ℕ) :
    rawPrice below weight targets (0 :: masks) fail = rawPrice below weight targets masks fail := by
  have cov : coveredDates (0 :: masks) = coveredDates masks := by
    unfold coveredDates
    simp
  unfold rawPrice
  rw [cov]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun z _ => ?_))
  refine congrArg (weight z * ·) ?_
  rw [List.map_cons, List.prod_cons, Nat.and_zero, unit z, one_mul]

/-- `rawPrice_zero` with the unit hypothesis needed only at the targets the price reads, which is
the form a table of rows can meet: a row index past the end of the table is never a target. -/
theorem rawPrice_zero_of_mem (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (unit : ∀ z ∈ targets, below z 0 = 1) (masks : List ℕ) (fail : ℕ) :
    rawPrice below weight targets (0 :: masks) fail = rawPrice below weight targets masks fail := by
  have cov : coveredDates (0 :: masks) = coveredDates masks := by
    unfold coveredDates
    simp
  unfold rawPrice
  rw [cov]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun z hz => ?_))
  refine congrArg (weight z * ·) ?_
  rw [List.map_cons, List.prod_cons, Nat.and_zero, unit z hz, one_mul]

#print axioms rawPrice_perm
#print axioms rawPrice_zero

/-- The mask of a set of dates, inverse to `unpack` on four-bit masks. -/
def pack (S : Finset (Fin 4)) : ℕ := ∑ d ∈ S, 2 ^ d.val

theorem unpack_pack (S : Finset (Fin 4)) : unpack (pack S) = S := by revert S; decide

theorem pack_lt (S : Finset (Fin 4)) : pack S < 16 := by revert S; decide

theorem pack_unpack {m : ℕ} (h : m < 16) : pack (unpack m) = m := by
  have key : ∀ i : Fin 16, pack (unpack i.val) = i.val := by decide
  simpa using key ⟨m, h⟩

theorem mem_subMasks {a r : ℕ} : a ∈ subMasks r ↔ a &&& r = a := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, decide_eq_true h⟩
    exact Nat.lt_succ_of_le (h ▸ Nat.and_le_right)

theorem subMasks_nodup (r : ℕ) : (subMasks r).Nodup := (List.nodup_range).filter _

theorem subMasks_lt {a r : ℕ} (h : a ∈ subMasks r) (hr : r < 16) : a < 16 :=
  lt_of_le_of_lt ((mem_subMasks.mp h) ▸ Nat.and_le_right) hr

/-- On four-bit masks, containment of the dates is containment of the masks. -/
theorem and_eq_self_of_subset {a r : ℕ} (ha : a < 16) (hr : r < 16)
    (h : unpack a ⊆ unpack r) : a &&& r = a := by
  have h1 : unpack (a &&& r) = unpack a := by
    rw [unpack_and]
    exact Finset.inter_eq_left.mpr h
  have h2 : a &&& r < 16 := lt_of_le_of_lt Nat.and_le_right hr
  rw [← pack_unpack h2, h1, pack_unpack ha]

/-- The inclusion-exclusion of `rawPrice`, read as a sum over the subsets of the required dates.
This is the form `Alive.RankMask.factors` states, so it is the last step before matching the two
prices. -/
theorem rawPrice_eq_sets (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (masks : List ℕ) (fail : ℕ) (hm : ∀ m ∈ masks, m < 16) (_hf : fail < 16)
    (hr : clearBits (coveredDates masks) fail < 16) :
    rawPrice below weight targets masks fail =
      ∑ D ∈ (unpack (clearBits (coveredDates masks) fail)).powerset,
        (-1 : ℚ) ^ D.card *
          ((targets.map fun z => weight z *
            ((masks.map fun m =>
              below z (pack ((D ∪ unpack fail) ∩ unpack m))).prod)).sum) := by
  rw [rawPrice, ← List.sum_toFinset _ (subMasks_nodup _)]
  refine Finset.sum_nbij' (fun a => unpack a) (fun D => pack D) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine Finset.mem_powerset.mpr ?_
    rw [← mem_subMasks.mp (List.mem_toFinset.mp ha), unpack_and]
    exact Finset.inter_subset_right
  · intro D hD
    refine List.mem_toFinset.mpr (mem_subMasks.mpr (and_eq_self_of_subset (pack_lt D) hr ?_))
    rw [unpack_pack]
    exact Finset.mem_powerset.mp hD
  · intro a ha
    exact pack_unpack (subMasks_lt (List.mem_toFinset.mp ha) hr)
  · intro D _
    exact unpack_pack D
  · intro a ha
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun z _ => ?_))
    refine congrArg (weight z * ·) (congrArg List.prod (List.map_congr_left fun m hmm => ?_))
    refine congrArg (below z) ?_
    have h16 : (a ||| fail) &&& m < 16 := lt_of_le_of_lt Nat.and_le_right (hm m hmm)
    rw [← unpack_or, ← unpack_and, pack_unpack h16]

/-- The price the fold actually charges: the inclusion-exclusion clipped at zero, as the
reference does.  Clipping is what makes a price nonnegative for an arbitrary list, which the
inclusion-exclusion is not for arbitrary fractions, and it is sound because the quantity it
bounds is a probability. -/
def blockPrice (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (masks : List ℕ) (fail : ℕ) : ℚ :=
  max 0 (rawPrice below weight targets masks fail)

theorem blockPrice_nonneg (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (masks : List ℕ) (fail : ℕ) : 0 ≤ blockPrice below weight targets masks fail :=
  le_max_left _ _

theorem blockPrice_perm (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    {masks masks' : List ℕ} (h : masks.Perm masks') (fail : ℕ) :
    blockPrice below weight targets masks fail = blockPrice below weight targets masks' fail := by
  rw [blockPrice, blockPrice, rawPrice_perm below weight targets h fail]

theorem blockPrice_zero (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (unit : ∀ z, below z 0 = 1) (masks : List ℕ) (fail : ℕ) :
    blockPrice below weight targets (0 :: masks) fail =
      blockPrice below weight targets masks fail := by
  rw [blockPrice, blockPrice, rawPrice_zero below weight targets unit masks fail]

/-- A price that is already a probability needs no clipping. -/
theorem blockPrice_eq_raw (below : ℕ → ℕ → ℚ) (weight : ℕ → ℚ) (targets : List ℕ)
    (masks : List ℕ) (fail : ℕ) (h : 0 ≤ rawPrice below weight targets masks fail) :
    blockPrice below weight targets masks fail = rawPrice below weight targets masks fail :=
  max_eq_right h

#print axioms rawPrice_eq_sets
#print axioms blockPrice_perm
#print axioms blockPrice_zero

open Finset in
/-- The product over the block's masks is the product over every lane, because a lane eligible
nowhere contributes one.  This is where `unroll_block`'s permutation is spent. -/
theorem prod_over_lanes {n : ℕ} (g : Finset (Fin 4) → ℚ) (hg : g ∅ = 1)
    (l : List ℕ) (mask : Fin n → Finset (Fin 4))
    (h : (l.map unpack).Perm ((univ.filter fun i => mask i ≠ ∅).toList.map mask)) :
    (l.map fun m => g (unpack m)).prod = ∏ i, g (mask i) := by
  have step : (l.map fun m => g (unpack m)).prod = (((l.map unpack).map g).prod) := by
    rw [List.map_map]
    rfl
  rw [step, (h.map g).prod_eq, List.map_map]
  have lanes : (((univ.filter fun i => mask i ≠ ∅).toList).map (g ∘ mask)).prod =
      ∏ i ∈ univ.filter fun i => mask i ≠ ∅, g (mask i) := Finset.prod_map_toList _ _
  rw [lanes, ← Finset.prod_filter_mul_prod_filter_not univ (fun i => mask i ≠ ∅)
    (fun i => g (mask i))]
  have rest : (∏ i ∈ univ.filter fun i => ¬ mask i ≠ ∅, g (mask i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have : mask i = ∅ := by
      have := (Finset.mem_filter.mp hi).2
      exact not_not.mp this
    rw [this, hg]
  rw [rest, mul_one]

open Finset in
/-- The block price as the inclusion-exclusion over date subsets with a product over every lane:
the exact shape of `Alive.RankMask.factors`, so the remaining step on w6's side is to read the
per-target fractions off `below` and the weight off the word count. -/
theorem rawPrice_eq_lanes {n : ℕ} (f : ℕ → Finset (Fin 4) → ℚ) (weight : ℕ → ℚ)
    (targets : List ℕ) (hone : ∀ z, f z ∅ = 1)
    (l : List ℕ) (fail : ℕ) (mask : Fin n → Finset (Fin 4))
    (hm : ∀ m ∈ l, m < 16) (hfail : fail < 16)
    (hr : clearBits (coveredDates l) fail < 16)
    (h : (l.map unpack).Perm ((univ.filter fun i => mask i ≠ ∅).toList.map mask)) :
    rawPrice (fun z m => f z (unpack m)) weight targets l fail =
      ∑ D ∈ (unpack (clearBits (coveredDates l) fail)).powerset,
        (-1 : ℚ) ^ D.card *
          ((targets.map fun z => weight z *
            ∏ i, f z (mask i ∩ (D ∪ unpack fail))).sum) := by
  rw [rawPrice_eq_sets _ weight targets l fail hm hfail hr]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun z _ => ?_))
  refine congrArg (weight z * ·) ?_
  have inner : ∀ m : ℕ, f z (unpack (pack ((D ∪ unpack fail) ∩ unpack m))) =
      (fun S => f z (S ∩ (D ∪ unpack fail))) (unpack m) := by
    intro m
    rw [unpack_pack, Finset.inter_comm]
  rw [List.map_congr_left fun m _ => inner m]
  exact prod_over_lanes (fun S => f z (S ∩ (D ∪ unpack fail)))
    (by rw [Finset.empty_inter, hone z]) l mask h

#print axioms prod_over_lanes
#print axioms rawPrice_eq_lanes

/-- A rank bank: one row per distinct target column of the alphabet, carrying the share of
targets with that column and, for each four-bit date set, the fraction of helpers below the
target on every date of the set.  The reference reads these four banks off the alphabet and
collapses equal columns, which is why a row carries a weight rather than standing for one
target. -/
structure Bank where
  rows : List (ℚ × (ℕ → ℚ))

/-- The targets of a bank, as indices into its rows. -/
def Bank.targets (B : Bank) : List ℕ := List.range B.rows.length

/-- The share of targets a row stands for. -/
def Bank.weight (B : Bank) (z : ℕ) : ℚ := ((B.rows[z]?).map Prod.fst).getD 0

/-- The fraction of helpers below the row's target on every date of a mask. -/
def Bank.below (B : Bank) (z m : ℕ) : ℚ := ((B.rows[z]?).map (fun r => r.2 m)).getD 0

/-- The price a bank charges for one closed block. -/
def bankPrice (B : Bank) (masks : List ℕ) (fail : ℕ) : ℚ :=
  blockPrice B.below B.weight B.targets masks fail

theorem bankPrice_nonneg (B : Bank) (masks : List ℕ) (fail : ℕ) :
    0 ≤ bankPrice B masks fail := blockPrice_nonneg _ _ _ _ _

theorem bankPrice_perm (B : Bank) {masks masks' : List ℕ} (h : masks.Perm masks') (fail : ℕ) :
    bankPrice B masks fail = bankPrice B masks' fail := blockPrice_perm _ _ _ h _

/-- A lane eligible nowhere is free under a bank, given that every row of the bank puts the
whole helper population below its target on the empty date set.  The hypothesis ranges over the
bank's own targets only: `Bank.below` reads zero past the end of the table, so a hypothesis over
every index could never be met. -/
theorem bankPrice_zero (B : Bank) (unit : ∀ z ∈ B.targets, B.below z 0 = 1) (masks : List ℕ)
    (fail : ℕ) : bankPrice B (0 :: masks) fail = bankPrice B masks fail := by
  rw [bankPrice, bankPrice, blockPrice, blockPrice,
    rawPrice_zero_of_mem _ _ _ unit masks fail]

/-- The unit hypothesis of `bankPrice_zero`, read off the rows. -/
theorem Bank.below_zero_of_rows (B : Bank) (rows : ∀ r ∈ B.rows, r.2 0 = 1) :
    ∀ z ∈ B.targets, B.below z 0 = 1 := by
  intro z hz
  have hlt : z < B.rows.length := List.mem_range.mp hz
  simp only [Bank.below, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  exact rows _ (List.getElem_mem hlt)

/-- The failure mask of a date: the date's own bit when the block closes on the final date. -/
def failWord (t : ℕ) (last : Bool) : ℕ := if last then dateMask t else 0

#print axioms bankPrice_perm

end CensusDp
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
