import Uniform2754ChainDetailedFinish
import Uniform2754ChainDetailedMeanMatch
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch ChainCompact.Page.Dataset Ledger2754
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

theorem mean : ChainBins.paid (plan store) 0 ≤ Mean.ceiling := by
  have e : Match store Mean.v 0 := fun k i r hr => Mean.aligned k i r hr
  exact (sumEq e).le.trans Mean.direct

theorem highPos : 0 ≤ largeBill (during deepRate) := by
  unfold largeBill
  refine sum_nonneg fun k _ => mul_nonneg (by positivity) ?_
  unfold Load.unscaled
  refine sum_nonneg fun i _ => mul_nonneg (by unfold Load.common; positivity) ?_
  simp only [during]
  split
  · split
    · refine sum_nonneg fun j _ => ?_
      unfold occurrenceCost avg
      refine div_nonneg (sum_nonneg fun a _ => mul_nonneg (Load.capPos _) ?_) (by positivity)
      refine div_nonneg (sum_nonneg fun r _ => ?_) (by positivity)
      unfold Masks.ind
      split <;> norm_num
    exact le_rfl
  exact le_rfl

/-- The two lanes share one verified plan and one receipt per width and load.
The mean now follows from the full pool, with no separate cap on ordinary cost. -/
theorem combined {lo hi : ℚ} (ok : Checks store) (h : ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    Fits (1945384271/10^5-S9.ceiling-151/138*(lo+hi)-Draw2754.gain) := by
  obtain ⟨pair,ordinary,deep,both⟩ := ClosedHigh.screenedPrices h
  obtain ⟨m,d⟩ := ChainBins.charges (authorized ok)
  rw [lowSplit] at m d
  have t := Tail2754.scaled
  rw [coreSplit] at t
  have pos := highPos
  have a := mean
  have b := S9.bound
  unfold Ledger2754.charge Uniform2754.scale at pair ordinary deep both m d
  unfold Mean.ceiling at a
  unfold S9.ceiling at b
  unfold Fits regularCost heavyCost S9.ceiling Ledger2754.charge External.reserve Uniform2754.scale Uniform2754.pad Draw2754.gain
  refine ⟨?_,?_,?_⟩
  · linarith only [d,b,pair,ordinary,both,deep,t]
  · linarith only [m,a,pair,ordinary,deep,pos,pool]
  · linarith only [t,both,deep,high]

theorem pooledBoth {lo hi : ℚ} (ok : Checks store) (h : ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine ⟨_,combined ok h high pool,?_⟩
  unfold S9.ceiling
  linarith only [pool]
#print axioms pooledBoth
end Uniform2754.ChainDetailed
