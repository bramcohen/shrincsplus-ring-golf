import Uniform2754LightDemandCheck
import Uniform2754LightWindowTile

/-! UNTESTED. Demand checks in fixed `k,x` tiles, restricted to the marked domain `tx, ty, tz < 2`.
`pairedAmount_live_marked` is `pairedAmount_live` with `tz < 2` available to the live premise (the marked
windows satisfy it), and `pairedAmount_of_demandTiles` bridges the tiled check to the amount equality.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem pairedAmount_live_marked {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (live : ∀ w, domain q w → w.tx < 2 → w.ty < 2 → w.tz < 2 → ordinary w + wild w.k ≠ 0 →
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
  have same := live w hw (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le c) (Nat.lt_succ_of_le d) zero
  rw [pairedPass_of_live arr w hw same, tablePass_of_slices u b q T arr p false false w hw]

def demandCheckM (u b q : ℕ) (p : Menu) (T W : WeightTable) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (w : Window) : Bool :=
  decide (2 ≤ w.tx) || decide (2 ≤ w.ty) || decide (2 ≤ w.tz) || (ordinary w + wild w.k == 0) ||
  (List.range (q-w.k-w.x+1)).all fun n => (List.range (n+1)).all fun e =>
    (T (firstZero w) n e == 0) || (W (weightKey q n w) n e == laneWeight u b q p false false w n e)

def demandTile (u b q : ℕ) (p : Menu) (T W : WeightTable) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (k x : ℕ) : Bool :=
  windowTile q k x (demandCheckM u b q p T W ordinary wild)

theorem pairedAmount_of_demandTiles {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (ok : ∀ k ≤ q, ∀ x, x ≤ q-k → demandTile u b q p T W ordinary wild k x = true) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild :=
  pairedAmount_live_marked arr ordinary wild fun w hw hx hy hz zero n hn e he nz => by
    have c := windowTiles_sound ok w hw
    simp only [demandCheckM, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at c
    rcases c with (((h | h) | h) | h) | h
    · omega
    · omega
    · omega
    · exact absurd h zero
    · rcases h n (by omega) e (by omega) with z | eq
      · exact absurd z nz
      · exact eq

#print axioms pairedAmount_live_marked
#print axioms pairedAmount_of_demandTiles
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
