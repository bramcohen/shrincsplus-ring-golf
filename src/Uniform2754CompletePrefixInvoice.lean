import Uniform2754CompletePartRate
import Uniform2754CompleteSum
import Uniform2754CompleteCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
open Finset Contacts Batch
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
open Late.Ordered.Auxiliary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

/-- A cell may use a cut, the ordered route or the terminal guard.
Each choice must fit the very same integer ledger. -/
inductive PrefixCell (G : ℕ → ℕ → ℕ → ℕ) (i : Fin 25) (j : Fin 44)
    (k : Fin 3) (m : Fin 8) (z : ℕ) : Prop where
  | projected {J : Type} [Fintype J]
      (R : PrefixRows ((interiorLoad i).val+1) j.val k m J)
      (price : 10^6 * Load.commonPrice k (interiorLoad i) * R.price G ≤ (z : ℚ)/2^20)
  | byOwners (v : ℕ × ℕ → ℚ)
      (rates : ∀ p ∈ Projected.pieces ((interiorLoad i).val+1) m,
        Projected.PieceRate G j.val ((interiorLoad i).val+1) k p (v p))
      (price : 10^6 * Load.commonPrice k (interiorLoad i) *
        (∑ p ∈ Projected.pieces ((interiorLoad i).val+1) m, v p) ≤ (z : ℚ)/2^20)
  | ordered (small : m.val < 7)
      (price : routeCell i j k m ≤ (z : ℚ)/2^20)
  | terminal (T : ℚ) (M : ℕ → ℚ)
      (rates : ∀ d ≤ (interiorLoad i).val+1, moment i j k d ≤ T * M d)
      (price : reviewProjected T M ((interiorLoad i).val+1) j.val (m.val+4) ≤ (z : ℚ)/2^20)

variable {G : ℕ → ℕ → ℕ → ℕ}

theorem PrefixCell.bound (cap : DegreeCap G) {i : Fin 25} (pos : 0 < i.val)
    {j : Fin 44} (hj : inRange j) {k : Fin 3} {m : Fin 8} {z : ℕ}
    (cell : PrefixCell G i j k m z) : charge i j k m ≤ (z : ℚ)/2^20 := by
  have inside : interior j.val := ⟨hj.1,hj.2.trans (by decide)⟩
  have low : 5 ≤ (interiorLoad i).val+1 := by simp only [interiorLoad]; omega
  have high : (interiorLoad i).val+1 ≤ 28 := (interiorLoad i).isLt
  cases cell with
  | projected R price =>
    unfold charge
    exact (mul_le_mul_of_nonneg_left (R.bound cap low high inside)
      (by unfold Load.commonPrice Load.common; positivity)).trans price
  | byOwners v rates price =>
    unfold charge
    exact (mul_le_mul_of_nonneg_left (Projected.sumRates cap low high inside v rates)
      (by unfold Load.commonPrice Load.common; positivity)).trans price
  | ordered small price => exact (orderedCell i j hj k m small).trans price
  | terminal T M rates price => exact (terminalCell i j hj k m T M rates).trans price

structure PrefixLedger (G : ℕ → ℕ → ℕ → ℕ) (i : Fin 25) (ticks : Ticks) : Prop where
  cell : ∀ j, inRange j → ∀ k m, Sizes.possible j.val ((interiorLoad i).val+1) k m →
    PrefixCell G i j k m (ticks j k m)
  total : (∑ j, ∑ k, ∑ m, ticks j k m) ≤ completeTicks i

theorem complete_of_prefix (cap : DegreeCap G)
    (rows : ∀ i : Fin 25, 0 < i.val → ∃ ticks, PrefixLedger G i ticks) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  apply complete
  intro i
  by_cases pos : 0 < i.val
  · obtain ⟨ticks,h⟩ := rows i pos
    exact ⟨ticks,fun j hj k m hm => PrefixCell.bound cap pos hj (h.cell j hj k m hm),h.total⟩
  have zero : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos pos)
  subst i
  exact ⟨_,paidFour⟩

#print axioms complete_of_prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
