import Uniform2754LightMarkedWeights
import Uniform2754LightPairedAmount

/-! UNTESTED. Zero prefix counts and zero arrival lanes require no continuation proof. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem pairedAmount_partial {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (live : ∀ w, domain q w → w.tx < 2 → w.ty < 2 → ordinary w + wild w.k ≠ 0 →
      ∀ n ≤ q-w.k-w.x, ∀ e ≤ n, T (firstZero w) n e ≠ 0 →
        W (weightKey q n w) n e = laneWeight u b q p false false w n e) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild := by
  unfold pairedAmount tableAmount prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_congr rfl fun s hs => ?_
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * pairedPass u b q T W w) =
    (if n == 0 then 0 else n * tablePass u b q p false false w (T (firstZero w)))
  by_cases zero : n = 0
  · simp [zero]
  obtain ⟨hv, a, c, d, hx, hy, hz⟩ :=
    (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
  have hw : domain q w := ⟨hv, by unfold w; omega, by unfold w; omega,
    by unfold w; omega, hx, hy, hz⟩
  have same := live w hw (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le c) zero
  rw [pairedPass_table w hw same]

theorem pairedAmount_live {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (live : ∀ w, domain q w → w.tx < 2 → w.ty < 2 → ordinary w + wild w.k ≠ 0 →
      ∀ n ≤ q-w.k-w.x, ∀ e ≤ n, T (firstZero w) n e ≠ 0 →
        W (weightKey q n w) n e = laneWeight u b q p false false w n e) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild := by
  exact pairedAmount_partial ordinary wild live

theorem MarkedWeights.partialAmount {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (ok : MarkedWeights u b q p W) (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild :=
  pairedAmount_partial ordinary wild fun w hw hx hy _ n hn e he _ =>
    ok.read w hw hx hy n e hn he

#print axioms MarkedWeights.partialAmount

theorem MarkedWeights.amount {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (ok : MarkedWeights u b q p W) (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild :=
  pairedAmount_live arr ordinary wild fun w hw hx hy _ n hn e he _ =>
    ok.read w hw hx hy n e hn he

#print axioms MarkedWeights.amount
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
