import Uniform2754FinalPCases
import Uniform2752DrawPInstance
set_option autoImplicit false
/-! Instance of the short/weak layer at the reference point P0: `shortWeak_P0 : ShortWeak P0 4 (28650/10000)`
and the recovered old statements `short_price_P0`, `weak_price_P0`, `weak_total_P0`.

Open faithfulness item: `shortRaw`, `shortGame`, `postedShortRaw` and `postedShortGame` (FinalPCap,
FinalPPostedCap) are NOT recovered at P0 here. That needs a bridge from the old `Spec` to `Spec P0`
(types, `key`, `game`); it is not a short rewrite. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

open Draw2754P.Instance (P0 acceptance_inst)

theorem scaled_inst : Final2754P.scaled P0 = Final2754.scaled := by
  unfold Final2754P.scaled Final2754.scaled
  rw [acceptance_inst]

/-- The three endpoint facts at the reference point that `decide +kernel` evaluated in the 2,754 file. -/
structure P0Facts : Prop where
  k : Alt131.c + 20*(9*16*(1/2/Final2754.scaled)/(2^40+1024))+1/2^344 ≤ (99/100/2^127 : ℚ)
  w : Alt131.c + Draw2754.acceptance *
      (Weak.ratio^94 * (1/2/Final2754.scaled) + Weak.tail) ≤ 28650/10000/2^127
  hd : (380688:ℚ) * Draw2754.acceptance ≤ 4

theorem shortWeak_P0 (F : P0Facts) : Final2754P.ShortWeak P0 4 (28650/10000) := by
  have k := F.k
  have w := F.w
  have e : ((4:ℚ)+16) = 20 := by norm_num
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [acceptance_inst]
    show (380688:ℚ) * Draw2754.acceptance ≤ 4
    exact F.hd
  · rw [scaled_inst, e]
    exact k
  · rw [scaled_inst, acceptance_inst]
    exact w

theorem clean_inst (base : Final2754.Clean) : Final2754P.Clean P0 := by
  unfold Final2754.Clean at base
  obtain ⟨u, hu, h⟩ := base
  exact ⟨u, hu, by rw [scaled_inst]; exact h⟩

theorem weak_price_P0 (F : P0Facts) (a : Wide.SetData) (base : Final2754.Clean) {n : ℕ} (hn : n ≤ Weak.Nmax) :
    Alt131.c + Draw2754.acceptance * Wide.mean a n ≤ 28650/10000/2^127 := by
  have h := Final2754P.weak_price P0 (shortWeak_P0 F) a (clean_inst base) hn
  rw [acceptance_inst] at h
  exact h

theorem weak_total_P0 (F : P0Facts) (a : Wide.SetData) (base : Final2754.Clean) {n q : ℕ}
    (hn : n ≤ Weak.Nmax) {early retry : ℚ} (he : early ≤ q*(1/10/2^127))
    (W : WindowSheet) (hA : ∀ q : ℕ, allowanceAt q = W.allowance q)
    (hr : retry ≤ W.allowance q/1000) :
    q*(Alt131.c + Draw2754.acceptance * Wide.mean a n) + early + retry ≤ 3 * W.allowance q := by
  rw [← hA q] at hr ⊢
  have h := Final2754P.weak_total P0 (shortWeak_P0 F) a (clean_inst base) hn he hr
  rw [acceptance_inst] at h
  exact h

theorem short_price_P0 (F : P0Facts) {K : Type} [Fintype K] (ν : Law K) (keys : K → Key) (q : ℕ)
    (hq : 1 ≤ q) (hu : q ≤ 380688)
    (W : WindowSheet) (hA : ∀ q : ℕ, allowanceAt q = W.allowance q)
    (h : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/Final2754.scaled) :
    q * Alt131.c + 20 * Sm.avg ν keys (q+8)+1/2^344 ≤ W.allowance q := by
  rw [← hA q]
  have h' : Sm.avg ν keys (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P0 := by
    rw [scaled_inst]; exact h
  have r := Final2754P.short_price P0 (shortWeak_P0 F) ν keys q hq hu h'
  have e : ((4:ℚ)+16) = 20 := by norm_num
  rw [e] at r
  exact r

end
end Short2755.Primary.RootGame.Alias29.External.Final2752P