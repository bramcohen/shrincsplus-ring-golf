import Uniform2754IncompleteD1Schedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open _root_.Uniform2754.D1 (Item)
variable {q t m L c : ℕ} {M N : ℕ → ℚ≥0}

theorem premiumMono (up : ∀ d ≤ q, M d ≤ N d) (p : ℚ≥0) (c : ℕ) :
    premium M q c p ≤ premium N q c p := by
  apply Finset.sup_le
  intro d hd
  have := mem_range.mp hd
  exact (div_le_div_of_nonneg_right (up (d+c) (by omega)) zero_le).trans
    (le_sup (f := fun j => N (j+c) / p^j) hd)

namespace Schedule
variable (s : Schedule) (book : hasPrices) (hi : q ≤ 28)

theorem missing (M : ℕ → ℚ≥0) (t m L c : ℕ) (unpriced :
    Layout.Backward.maxTravel m q L < 2048-L ∨ c < 2 ∨ q < c ∨ c ≤ L) :
    (s.bill book M q t m hi).priceAt M L c = 0 := by
  rw [Bill.priceAt]
  split
  · rename_i h
    have sel : useForest s.forest q L = true := by
      have e : s.explicit q m L = true := h.1
      simp only [explicit,Bool.or_eq_true,decide_eq_true_eq] at e
      exact e.resolve_right (fun u => h.2.1 u.2)
    exact (chooseCount book M m t sel hi h.2.2.2).choose_spec.1 (by omega)
  rfl

theorem ceiling (up : ∀ d ≤ q, M d ≤ N d) (t m L c : ℕ)
    {a : Item} (mem : a ∈ _root_.Uniform2754.D1.prices)
    (fit : applies m L (Secondary.height t L) c a) :
    (s.bill book M q t m hi).priceAt M L c ≤ cost N q c a := by
  rw [Bill.priceAt]
  split
  · rename_i h
    have sel : useForest s.forest q L = true := by
      have e : s.explicit q m L = true := h.1
      simp only [explicit,Bool.or_eq_true,decide_eq_true_eq] at e
      exact e.resolve_right (fun u => h.2.1 u.2)
    have best := (chooseCount book M m t sel hi h.2.2.2).choose_spec.2 a mem fit
    exact best.trans (mul_le_mul_of_nonneg_left (premiumMono up _ _) zero_le)
  exact zero_le

#print axioms missing
#print axioms ceiling
end Schedule
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
