import Uniform2754IncompletePrefixUnused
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
variable {p : Fin q → Spot → ℚ} {a C w : ℚ} {d c : ℕ}

theorem weightedRoll (nn : ∀ i z, 0 ≤ p i z) (hw : 0 ≤ w)
    (T : Finset (Fin q)) (s : Finset Spot) (ys : List (Fin q))
    (enough : c + ys.length ≤ d + s.card)
    (base : ∀ b ⊆ s, c ≤ d+b.card → w * restrictedBill p (unused T ys) b ≤ C * a^b.card) :
    w * restrictedBill p T s ≤ C * Extra.roll a p ys s := by
  induction ys generalizing s T with
  | nil => rw [Extra.roll]; exact base s (Subset.refl _) (by simpa using enough)
  | cons i ys ih =>
    rw [List.length_cons] at enough
    refine (mul_le_mul_of_nonneg_left (consume nn i T s) hw).trans ?_
    rw [Extra.roll,mul_add,mul_add,mul_sum,mul_sum]
    refine add_le_add (ih (T.erase i) s (by omega) base) (sum_le_sum fun z hz => ?_)
    have card := card_erase_add_one hz
    rw [mul_left_comm w,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (ih (T.erase i) (s.erase z) (by omega)
      (fun b hb => base b (hb.trans (erase_subset z s)))) (nn _ _)

#print axioms weightedRoll
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
