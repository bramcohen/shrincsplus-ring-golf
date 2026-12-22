import Uniform2754LightMarkedAmount

/-! UNTESTED. An interior sparse demand check: projected weights are compared only for windows with binary
inherited tags, nonzero prefix demand `ordinary + wild`, and nonzero arrival lanes. `pairedAmount_of_demand`
turns the slice check into `pairedAmount = tableAmount` through `pairedAmount_live`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def demandCheck (u b q : ℕ) (p : Menu) (T W : WeightTable) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (w : Window) : Bool :=
  decide (2 ≤ w.tx) || decide (2 ≤ w.ty) || (ordinary w + wild w.k == 0) ||
  (List.range (q-w.k-w.x+1)).all fun n => (List.range (n+1)).all fun e =>
    (T (firstZero w) n e == 0) || (W (weightKey q n w) n e == laneWeight u b q p false false w n e)

theorem pairedAmount_of_demand {u b q : ℕ} {p : Menu} {T W : WeightTable}
    (arr : ∀ k ≤ q, arrivalSlice u b q T k = true)
    (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (ok : ∀ k ≤ q, windowSlice q k (demandCheck u b q p T W ordinary wild) = true) :
    pairedAmount u b q T W ordinary wild = tableAmount u b q p T ordinary wild :=
  pairedAmount_live arr ordinary wild fun w hw hx hy zero n hn e he nz => by
    have c := windowSlice_sound ok w hw
    simp only [demandCheck, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at c
    rcases c with ((h | h) | h) | h
    · omega
    · omega
    · exact absurd h zero
    · rcases h n (by omega) e (by omega) with z | eq
      · exact absurd z nz
      · exact eq

#print axioms pairedAmount_of_demand
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
