import Alias29Factor
import Alias29Sweep
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Ring

/-! Signed threshold expansion for the four-slot chain rows.
Each helper draws one complete digit word, shared across its tested slots.
Ranks are labelled, so equal digit words occur with their multiplicities.
The cap is the maximum digit, not the number of digit values. -/
namespace Uniform2754.ChainMask
open Finset Alias29.Transform
open scoped Classical
noncomputable section

abbrev Quad := Fin 4 → ℕ
abbrev Mask := Finset (Fin 4)

structure Route where
  test : Mask
  auto : Mask

variable {R H : Type} [Fintype R] [Fintype H] [DecidableEq H]
  (cap : ℕ) (digit : R → Quad)

def top : Quad := fun _ => cap + 1

/-- Inclusive cumulative histogram f. Each row is a whole rank. -/
def histogram (x : Quad) :=
  (univ.filter fun z => ∀ i, digit z i ≤ x i).card

def count (S : Mask) (t : Quad) :=
  (univ.filter fun z => ∀ i ∈ S, digit z i < t i).card

/-- For test(l,r) take S = [l,r). Unselected coordinates stay at cap.
A zero threshold on any selected coordinate annihilates the entire test. -/
def lookup (S : Mask) (t : Quad) :=
  if ∀ i ∈ S, t i ≠ 0 then histogram digit (fun i => if i ∈ S then t i - 1 else cap) else 0

theorem lookup_eq (hc : ∀ z i, digit z i ≤ cap) (S : Mask) (t : Quad) :
    lookup cap digit S t = count digit S t := by
  unfold lookup count histogram
  split
  · rename_i ht
    apply congrArg Finset.card
    apply filter_congr
    intro z _
    constructor
    · intro h i hi
      have v := h i
      simp only [if_pos hi] at v
      have := ht i hi
      omega
    · intro h i
      dsimp only
      split
      · rename_i hi
        have := h i hi
        omega
      · exact hc z i
  · rename_i ht
    symm
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun z hz =>
      ht fun i hi => Nat.ne_of_gt ((Nat.zero_le _).trans_lt ((mem_filter.mp hz).2 i hi))

def signal (a : Route) (z : R) : Quad := fun i =>
  max (if i ∈ a.auto then cap + 1 else 0) (if i ∈ a.test then digit z i + 1 else 0)

omit [Fintype R] in
theorem signal_le (hc : ∀ z i, digit z i ≤ cap) (a : Route) (z : R) :
    signal cap digit a z ≤ top cap := by
  intro i
  unfold signal top
  apply _root_.max_le
  · split
    · exact le_rfl
    · exact Nat.zero_le _
  · split
    · exact Nat.succ_le_succ (hc z i)
    · exact Nat.zero_le _

omit [Fintype R] in
theorem signal_iff (a : Route) (z : R) (t : Quad) (ht : t ≤ top cap) :
    signal cap digit a z ≤ t ↔
      (∀ i ∈ a.auto, t i = cap+1) ∧ (∀ i ∈ a.test, digit z i < t i) := by
  simp only [Pi.le_def, signal, max_le_iff, forall_and]
  constructor
  · rintro ⟨ha,hs⟩
    constructor
    · intro i hi
      exact le_antisymm (ht i) (by simpa [hi] using ha i)
    · intro i hi
      exact Nat.lt_of_succ_le (by simpa [hi] using hs i)
  · rintro ⟨ha,hs⟩
    constructor
    · intro i
      split
      · exact (ha i (by assumption)).ge
      · exact Nat.zero_le _
    · intro i
      split
      · exact Nat.succ_le_of_lt (hs i (by assumption))
      · exact Nat.zero_le _

/-- The un[:,j] factor for a visit or departure is an equality to cap+1. -/
def column (a : Route) (t : Quad) : ℕ :=
  if ∀ i ∈ a.auto, t i = cap+1 then lookup cap digit a.test t else 0

omit [Fintype H] [DecidableEq H] in
theorem row_eq (hc : ∀ z i, digit z i ≤ cap) (a : H → Route)
    (t : Quad) (ht : t ≤ top cap) (j : H) :
    row (fun k => signal cap digit (a k)) (fun _ _ => 1) t j =
      (column cap digit (a j) t : ℚ) := by
  unfold row column
  simp only [signal_iff cap digit _ _ t ht, lookup_eq cap digit hc]
  split
  · rename_i h
    simp only [and_iff_right h]
    simp [count]
  · rename_i h
    simp [h]

/-- Signed forward differences. For a score vanishing at zero, the zero
threshold gives the lower padding. 'diff' supplies the upper padding. -/
def weight (g : ℕ → ℕ) (t : Quad) : ℤ :=
  diff 4 (cap+1) (fun m => g (lookup cap digit univ m)) t

def covered (a : H → Route) (z : H → R) :=
  count digit univ (maximum (fun k => signal cap digit (a k)) z)

/-- Exact signed expansion with fixed slot masks, before multiplying by
direction counts. No independence of the four digits within a rank. -/
theorem ranks (hc : ∀ z i, digit z i ≤ cap) (a : H → Route) (g : ℕ → ℕ) :
    (∑ z : H → R, (g (covered cap digit a z) : ℚ)) =
      ∑ t ∈ box (top cap), (weight cap digit g t : ℚ) *
        ∏ j, (column cap digit (a j) t : ℚ) := by
  have e := factor (fun j => signal cap digit (a j)) (fun _ _ => 1) (top cap)
    (fun j z => signal_le cap digit hc (a j) z) (fun m => (g (count digit univ m) : ℚ))
  simp only [prod_const_one, mul_one] at e
  refine e.trans (sum_congr rfl fun t ht => ?_)
  rw [weight, diffEq]
  simp only [lookup_eq cap digit hc]
  exact congrArg _ (prod_congr rfl fun j _ => row_eq cap digit hc a t ((inside _ _).mp ht) j)

/-- Sum independently selectable routes after taking the four differences.
Each scalar may include direction copies, an empty-boundary mask test and
a slot rate. It is fixed before drawing the associated rank word. -/
theorem grouped {A : H → Type} [∀ j, Fintype (A j)]
    (hc : ∀ z i, digit z i ≤ cap) (route : (j : H) → A j → Route)
    (mass : (j : H) → A j → ℚ) (g : ℕ → ℕ) :
    (∑ a : (j : H) → A j, (∑ z : H → R,
      (g (covered cap digit (fun j => route j (a j)) z) : ℚ)) * ∏ j, mass j (a j)) =
      ∑ t ∈ box (top cap), (weight cap digit g t : ℚ) *
        ∏ j, ∑ b : A j, (column cap digit (route j b) t : ℚ) * mass j b := by
  simp_rw [ranks cap digit hc, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Fintype.prod_sum (κ := A) (fun j b => (column cap digit (route j b) t : ℚ) * mass j b),
      mul_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib, mul_assoc]

/-- One of the twelve integer bins. The two natural subtractions implement
the nonnegative clamp before the minimum. -/
def binScore (N d f : ℕ) :=
  min (4096*f - 2048*N / 2^d) (4096*N / 2^d - 2048*f)

theorem bin_signed (N d f : ℕ) :
    (binScore N d f : ℤ) = max 0 (min
      ((4096:ℤ)*f - ((2048*N / 2^d : ℕ) : ℤ))
      (((4096*N / 2^d : ℕ) : ℤ) - 2048*f)) := by
  unfold binScore
  omega

/-- The expression on the right is the bin convention of Alias29BinMass,
including the special d=0 branch. -/
theorem bin_eq (N d f : ℕ) (hf : f ≤ N) :
    binScore N d f = if d = 0 then 2*f*2048 - N*2048
      else min (2*f*2048 - N*2048/2^d) (N*4096/2^d - f*2048) := by
  unfold binScore
  split
  · subst d
    simp only [pow_zero, Nat.div_one]
    omega
  · rw [show 2*f*2048 = 4096*f by ring, mul_comm N 2048, mul_comm N 4096, mul_comm f 2048]

/-- The exact 16 signed corners of the four successive padded -diff calls.
Threshold x indexes histogram entry x-1 on every non-padding coordinate. -/
theorem padded (N d : ℕ) (t : Quad) :
    weight cap digit (binScore N d) t = sweep 4 fun s =>
      let x := corner t s
      if (∀ i, x i ≤ cap+1) ∧ (∀ i, x i ≠ 0) then
        (binScore N d (histogram digit (fun i => x i - 1)) : ℤ)
      else 0 := by
  unfold weight diff
  apply congrArg (sweep 4)
  funext s
  dsimp only [corner]
  by_cases hi : ∀ i, t i + (s i).val ≤ cap+1
  · by_cases lo : ∀ i, t i + (s i).val ≠ 0
    · simp only [lookup, mem_univ, forall_const, if_true, hi, true_and]
      rw [if_pos lo, if_pos lo]
    · simp only [lookup, mem_univ, forall_const, if_true, hi, lo, and_false, if_false]
      simp [binScore]
  · simp only [hi, false_and, if_false]

#print axioms padded
#print axioms bin_signed
#print axioms ranks
#print axioms grouped
end
end Uniform2754.ChainMask
