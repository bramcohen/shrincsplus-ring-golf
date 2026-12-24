import Uniform2754FinalPCases
import Uniform2754DrawPInstance
/-! Instance of the short/weak layer at the reference point P0: `shortWeak_P0 : ShortWeak P0 4 (28650/10000)`
and the recovered old statements `short_price_P0`, `weak_price_P0`, `weak_total_P0`.

Open faithfulness item: `shortRaw`, `shortGame`, `postedShortRaw` and `postedShortGame` (FinalPCap,
FinalPPostedCap) are NOT recovered at P0 here. That needs a bridge from the old `Spec` to `Spec P0`
(types, `key`, `game`); it is not a short rewrite. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open Draw2754P.Instance (P0 acceptance_inst)

theorem scaled_inst : Final2754P.scaled P0 = Final2754.scaled := by
  unfold Final2754P.scaled Final2754.scaled
  rw [acceptance_inst]

theorem shortWeak_P0 : Final2754P.ShortWeak P0 4 (28650/10000) := by
  have k : Alt131.c + 20*(9*16*(1/2/Final2754.scaled)/(2^40+1024))+1/2^344 ≤ (99/100/2^127 : ℚ) :=
    by decide +kernel
  have w : Alt131.c + Draw2754.acceptance *
      (Weak.ratio^94 * (1/2/Final2754.scaled) + Weak.tail) ≤ 28650/10000/2^127 := by
    decide +kernel
  have e : ((4:ℚ)+16) = 20 := by norm_num
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [acceptance_inst]
    show (380688:ℚ) * Draw2754.acceptance ≤ 4
    decide +kernel
  · rw [scaled_inst, e]
    exact k
  · rw [scaled_inst, acceptance_inst]
    exact w

theorem clean_inst (base : Final2754.Clean) : Final2754P.Clean P0 := by
  unfold Final2754.Clean at base
  obtain ⟨u, hu, h⟩ := base
  exact ⟨u, hu, by rw [scaled_inst]; exact h⟩

theorem weak_price_P0 (a : Wide.SetData) (base : Final2754.Clean) {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Alt131.c + Draw2754.acceptance * Wide.mean a n ≤ 28650/10000/2^127 := by
  have h := Final2754P.weak_price P0 shortWeak_P0 a (clean_inst base) hn
  rw [acceptance_inst] at h
  exact h

theorem weak_total_P0 (a : Wide.SetData) (base : Final2754.Clean) {n q : ℕ}
    (hn : n ≤ Weak.Nmax) {early retry : ℚ} (he : early ≤ q*(1/10/2^127))
    (hr : retry ≤ allowanceAt q/1000) :
    q*(Alt131.c + Draw2754.acceptance * Wide.mean a n) + early + retry ≤ 3 * allowanceAt q := by
  have h := Final2754P.weak_total P0 shortWeak_P0 a (clean_inst base) hn he hr
  rw [acceptance_inst] at h
  exact h

theorem short_price_P0 {K : Type} [Fintype K] (ν : Law K) (keys : K → Key) (q : ℕ)
    (hq : 1 ≤ q) (hu : q ≤ 380688)
    (h : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/Final2754.scaled) :
    q * Alt131.c + 20 * Sm.avg ν keys (q+8)+1/2^344 ≤ allowanceAt q := by
  have h' : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P0 := by
    rw [scaled_inst]; exact h
  have r := Final2754P.short_price P0 shortWeak_P0 ν keys q hq hu h'
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at r
  exact r

end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
