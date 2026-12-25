import Uniform2752LightCellReceipt
import Uniform2754LightTraceCompactCap
import Uniform2754LightInitStripCap

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightCompactReceipt` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Compact initial and later witnesses connected to the per-k ceilings of the warm terminal. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (traceSum StripInputs initialCell stripCell bareCell traceSum_one_perColumn_le
  traceSum_compact_le traceSum_tail_le)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The strip inputs of the warm direct family at load `t`, width `i` and first count `k`. -/
def warmInputs (h : WarmRest) (t : Fin 28) (lo : 3 ≤ t.val) (i : Fin 3) (k : ℕ) : StripInputs :=
  ((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k

/-- UNTESTED. The per-`k` ceilings of the warm terminal from compact witnesses: for `b = 1` a witness per column and the actual ceiling total, for `b > 1`
with `k < 10` separate prefix and suffix witnesses, for `10 <= k` the suffix alone. The existing `warmTrace_of_cases` and the three case bounds are
reused; no wrapper around the terminal is added. -/
theorem warmTrace_of_compact (h : WarmRest) (ceil : Fin 28 → ℕ → Fin 3 → ℕ → ℕ)
    (initial : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → b = 1 →
      ∃ (dC : ℕ → StripInputs) (ceilX : ℕ → ℕ),
        (∀ x, x < t.val+1+1-k → initialCell (t.val+1) i k (warmInputs base h t lo i k) x = initialCell (t.val+1) i k (dC x) x) ∧
        (∀ x, x < t.val+1+1-k → initialCell (t.val+1) i k (dC x) x ≤ ceilX x) ∧
        _root_.Uniform2754.LightCost.sumTo ceilX (t.val+1+1-k) ≤ ceil t b i k)
    (late : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → k < 10 →
      ∃ (dP dS : StripInputs) (ceil1 : ℕ → ℕ) (cap1 cap2 : ℕ),
        _root_.Uniform2754.LightCost.sumTo (stripCell (t.val+1) i k (warmInputs base h t lo i k) b) (min (t.val+1+1-k) (10-k)) =
          _root_.Uniform2754.LightCost.sumTo (stripCell (t.val+1) i k dP b) (min (t.val+1+1-k) (10-k)) ∧
        (∀ x, x < min (t.val+1+1-k) (10-k) → stripCell (t.val+1) i k dP b x ≤ ceil1 x) ∧
        _root_.Uniform2754.LightCost.sumTo ceil1 (min (t.val+1+1-k) (10-k)) ≤ cap1 ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 → b < 7 →
          (warmInputs base h t lo i k).menu b = dS.menu b ∧ (warmInputs base h t lo i k).lanes b = dS.lanes b ∧
          ∀ j, j < (t.val+1+1-k) - min (t.val+1+1-k) (10-k) →
            (warmInputs base h t lo i k).counts b (min (t.val+1+1-k) (10-k) + j) = dS.counts b (min (t.val+1+1-k) (10-k) + j)) ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 → b = 7 → ∀ j, j < (t.val+1+1-k) - min (t.val+1+1-k) (10-k) →
          (warmInputs base h t lo i k).first (min (t.val+1+1-k) (10-k) + j) = dS.first (min (t.val+1+1-k) (10-k) + j)) ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 →
          _root_.Uniform2754.LightCost.sumTo (fun j => bareCell (t.val+1) i k dS b (min (t.val+1+1-k) (10-k) + j))
            ((t.val+1+1-k) - min (t.val+1+1-k) (10-k)) ≤ cap2) ∧
        cap1 + (warmInputs base h t lo i k).wild b * cap2 ≤ ceil t b i k)
    (tail : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → 10 ≤ k →
      ∃ (ceilT : ℕ → ℕ) (capT : ℕ),
        ((warmInputs base h t lo i k).wild b ≠ 0 → ∀ j, j < t.val+1+1-k →
          bareCell (t.val+1) i k (warmInputs base h t lo i k) b j ≤ ceilT j) ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 → _root_.Uniform2754.LightCost.sumTo ceilT (t.val+1+1-k) ≤ capT) ∧
        (warmInputs base h t lo i k).wild b * capT ≤ ceil t b i k) :
    ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k := by
  apply warmTrace_of_cases base h ceil
  · intro t lo b hb hb8 i k hk hb1
    obtain ⟨dC, ceilX, hcell, hle, hsum⟩ := initial t lo b hb hb8 i k hk hb1
    subst hb1
    exact traceSum_one_perColumn_le (t.val+1) i k _ dC ceilX (ceil t 1 i k) hcell hle hsum
  · intro t lo b hb hb8 i k hk hb1 hk10
    obtain ⟨dP, dS, ceil1, cap1, cap2, hpre, hk1, hs1, hmid, hlast, hcap, hfin⟩ := late t lo b hb hb8 i k hk hb1 hk10
    exact Nat.le_trans
      (traceSum_compact_le (t.val+1) i k _ dP dS b hb1 (by omega) ceil1 cap1 cap2 hpre hk1 hs1 hmid hlast hcap) hfin
  · intro t lo b hb hb8 i k hk hb1 hk10
    obtain ⟨ceilT, capT, h1, h2, hfin⟩ := tail t lo b hb hb8 i k hk hb1 hk10
    exact Nat.le_trans (traceSum_tail_le (t.val+1) i k _ b hk10 hb1 ceilT capT h1 h2) hfin

#print axioms warmTrace_of_compact
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
