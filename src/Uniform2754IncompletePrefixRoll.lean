import Uniform2754IncompletePrefixConsume
import Uniform2754IncompletePrefixFresh
import Uniform2754HighSourceOrbitFirstEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {p : Fin q → Spot → ℚ} {a C : ℚ}

def unused (T : Finset (Fin q)) : List (Fin q) → Finset (Fin q)
  | [] => T
  | i::ys => unused (T.erase i) ys

theorem rollBound (nn : ∀ i z, 0 ≤ p i z) (T : Finset (Fin q)) (s : Finset Spot)
    (ys : List (Fin q)) (base : ∀ b ⊆ s, restrictedBill p (unused T ys) b ≤ C * a^b.card) :
    restrictedBill p T s ≤ C * Extra.roll a p ys s := by
  induction ys generalizing s T with
  | nil => rw [Extra.roll]; exact base s (Subset.refl _)
  | cons i ys ih =>
    rw [Extra.roll,mul_add,mul_sum]
    refine (consume nn i T s).trans (add_le_add (ih (T.erase i) s base) ?_)
    refine sum_le_sum fun z _ => ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (ih (T.erase i) (s.erase z)
      (fun b hb => base b (hb.trans (erase_subset z s)))) (nn _ _)

theorem rollColumns (nn : ∀ i z, 0 ≤ p i z) (s : Finset Spot) (ys : List (Fin q))
    (cap : ∀ z ∈ s, ∑ i ∈ unused univ ys, p i z ≤ a) :
    columns p s ≤ Extra.roll a p ys s := by
  have base (b : Finset Spot) (hb : b ⊆ s) :
      restrictedBill p (unused univ ys) b ≤ 1 * a^b.card := by
    rw [one_mul]
    exact freshCap nn _ _ fun z hz => cap z (hb hz)
  have lim := rollBound nn _ s ys base
  simpa [restrictedBill,choices,fee,columns] using lim

#print axioms rollBound
#print axioms rollColumns
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
