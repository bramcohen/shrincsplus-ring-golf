import Uniform2754ChainWarmProofTraceLagBundle
import Uniform2754ChainWarmProofTraceLagFocus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)


open WarmCore.Token (accumulate)

theorem focusEq (g c G C b n h : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    Lag.focus g c G C b n h f =
      Lag.route g c G C b n (fun t u k z => if t=h then f u k z else 0) := by
  unfold Lag.focus Lag.route
  simp only [accumulated]
  have zero (u v : ℕ) (hn : u+v ≠ h) :
      (∑ z ∈ range (C+1),∑ w ∈ range (c-C+1),
        if u+v+(z+w) ≤ n ∧ n-(u+v+(z+w)) ≤ b then
          WarmCore.Token.comb G u * 4^u * (WarmCore.Token.comb (g-G) v * 2^v) *
          (WarmCore.Token.comb C z * 4^z) * (WarmCore.Token.comb (c-C) w * 2^w) *
          WarmCore.Token.comb b (n-(u+v+(z+w))) * (if u+v=h then f u (z+w) z else 0)
        else 0) = 0 := by simp [hn]
  split
  next hh =>
    apply sum_congr rfl
    intro u _
    split
    next hu =>
      symm
      rw [sum_eq_single_of_mem (h-u) (mem_range.mpr (by omega))]
      · symm; rw [show u+(h-u)=h by omega,if_pos hh]
        try simp only [if_true]
        apply Eq.trans _ (sum_subset (range_mono (show min C (n-h)+1 ≤ C+1 by omega)) ?_)
        · apply sum_congr rfl
          intro z hz
          apply sum_subset (range_mono (show min (c-C) (n-h-z)+1 ≤ c-C+1 by omega))
          intro w hw hn
          simp only [mem_range] at hw hn
          simp [show ¬h+(z+w)≤n by omega]
        intro z hz hn
        simp only [mem_range] at hz hn
        apply sum_eq_zero
        intro w _
        simp [show ¬h+(z+w)≤n by omega]
      intro v _ hv
      split
      · exact zero u v (by omega)
      rfl
    next hu =>
      symm
      apply sum_eq_zero
      intro v hv
      simp only [mem_range] at hv
      split
      · exact zero u v (by omega)
      rfl
  next hh =>
    symm
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    split
    · exact zero u v (by omega)
    rfl

theorem focusedLateEq (x y q count i g c F G C a h d : ℕ) :
    Lag.focusedLate x y q count i g c F G C a h d = Lag.latePack x y q count i g c F G C a h d := by
  unfold Lag.focusedLate Lag.latePack
  rw [focusEq]
  congr 1
  funext t u b z
  split
  next e => rw [e]
  rfl

theorem focusedEarlyEq (x y q d count a h : ℕ) (B : Lag.PriceBook) (s : Lag.Point) :
    Lag.focusedEarly x y q d count a h B s = Lag.earlyPack x y q d count a h B s := by
  simp only [Lag.focusedEarly,Lag.earlyPack,focusedLateEq]

theorem focusedGatherEq (B : WarmCore.Cube) (q d count a h : ℕ)
    (R : List (Lag.Point × ℕ)) (k r y radix : ℕ) :
    Lag.focusedGather B q d count a h R k r y radix = Lag.gather B q d count a h R k r y radix := by
  simp only [Lag.focusedGather,Lag.gather,Lag.focusedBeam,Lag.beam,focusedEarlyEq]

#print axioms focusedGatherEq
