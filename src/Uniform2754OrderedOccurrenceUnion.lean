import Alias29ContactsPartition
import Uniform2754OrderedUnionBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (21): the union bound at the level of `occurrenceCost`, the quantity `physCost` is built from.
`occurrenceCost p k n = avg (fun a => unitCap k * avg (fun r => ind (p k n a r)))`.  If every outcome `(a, r)` of
the occurrence `p` lies in one of the occurrences `q i` (`i` in a finite set `s`), then

  `occurrenceCost p k n <= sum_{i in s} occurrenceCost (q i) k n`    (given `0 <= unitCap k`).

Helpers: `avg_mono_ord` (monotone) and `avg_sum_ord` (average of a finite sum).  They sit in the project's
`Reentry` namespace next to `avg` and `occurrenceCost`, with the `_ord` suffix to stay clear of other names.

Consumer: the union step of the ordered inequality `cellWeight * physCost <= shapesSum`
(`OrderedSoundSkeleton.orderedSound_of_bound`): take `p` the complete-class occurrence and `q i` the placement
occurrences.  The remaining obligations are (i) the containment `p -> some q i` and (ii) the placement cost
`occurrenceCost (q i) = fee`.  Nothing else uses it yet.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical

theorem avg_mono_ord {A : Type} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  have hc : (0 : ℚ) ≤ (Fintype.card A : ℚ) := Nat.cast_nonneg _
  have hs : ∑ a, f a ≤ ∑ a, g a := sum_le_sum fun a _ => h a
  first
    | exact div_le_div_of_nonneg_right hs hc
    | gcongr

theorem avg_sum_ord {A ι : Type} [Fintype A] (s : Finset ι) (f : ι → A → ℚ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem occurrenceCost_union {ι : Type} (s : Finset ι) (p : Occurrence) (q : ι → Occurrence)
    (k : Fin 3) (n : ℕ) (hU : 0 ≤ Load.unitCap k)
    (h : ∀ a r, p k n a r → ∃ i ∈ s, q i k n a r) :
    occurrenceCost p k n ≤ ∑ i ∈ s, occurrenceCost (q i) k n := by
  unfold occurrenceCost
  have h1 : avg (fun a : Bucket n => Load.unitCap k * avg (fun r : Ticket => Masks.ind (p k n a r))) ≤
      avg (fun a : Bucket n => ∑ i ∈ s, Load.unitCap k * avg (fun r : Ticket => Masks.ind (q i k n a r))) :=
    avg_mono_ord fun a =>
      Uniform2754.OrderedUnion.avg_ind_union_scaled _ hU s (fun r => p k n a r) (fun i r => q i k n a r) (h a)
  have h2 := avg_sum_ord s
    (fun i (a : Bucket n) => Load.unitCap k * avg (fun r : Ticket => Masks.ind (q i k n a r)))
  exact h1.trans h2.le

/-- The union bound with the nonnegativity of `unitCap` supplied by `Load.capPos`. -/
theorem occurrenceCost_union_cap {ι : Type} (s : Finset ι) (p : Occurrence) (q : ι → Occurrence)
    (k : Fin 3) (n : ℕ) (h : ∀ a r, p k n a r → ∃ i ∈ s, q i k n a r) :
    occurrenceCost p k n ≤ ∑ i ∈ s, occurrenceCost (q i) k n :=
  occurrenceCost_union s p q k n (Load.capPos k) h

#print axioms avg_mono_ord
#print axioms occurrenceCost_union_cap
#print axioms avg_sum_ord
#print axioms occurrenceCost_union

end Short2755.Primary.RootGame.Alias29.Reentry
