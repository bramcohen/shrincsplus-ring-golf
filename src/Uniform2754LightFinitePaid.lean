import Uniform2754LightCompactReceipt
import Uniform2754LightInitViewFull
import Uniform2754LightStripFree

/-! UNTESTED. The compact receipt with field-level witnesses: the stage one agreement premise replaced by field facts and the tail premise by the zero wild shortcut. -/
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
open _root_.Uniform2754.LightCost (sumTo)

open _root_.Uniform2754.LightNumericBill (initialCell_eq_fields tail_witness_of_zero_wild)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The per-`k` ceilings of the warm terminal with the stage one premise at field level: for each column a compact witness agreeing with the warm
inputs on the root slice, wild count, menu, lanes and root counts, and, only for a nonzero wild count, on the finite count data. The agreement of the
whole `initialCell` is not assumed (`initialCell_eq_fields`). The late premise is `warmTrace_of_compact`'s, and the tail premise is replaced by the zero
wild shortcut: `10 <= k` with zero wild needs no witness. -/
theorem warmTrace_of_fields (h : WarmRest) (ceil : Fin 28 → ℕ → Fin 3 → ℕ → ℕ)
    (initial : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → b = 1 →
      ∃ (dC : ℕ → StripInputs) (ceilX : ℕ → ℕ),
        (∀ x, x < t.val+1+1-k → ∀ a, (warmInputs base h t lo i k).ordinary 1 x 0 0 a 0 0 = (dC x).ordinary 1 x 0 0 a 0 0) ∧
        (∀ x, x < t.val+1+1-k → (warmInputs base h t lo i k).wild 1 = (dC x).wild 1) ∧
        (∀ x, x < t.val+1+1-k → (warmInputs base h t lo i k).menu 1 = (dC x).menu 1) ∧
        (∀ x, x < t.val+1+1-k → (warmInputs base h t lo i k).lanes 1 = (dC x).lanes 1) ∧
        (∀ x, x < t.val+1+1-k → k+x ≤ t.val+1 → ∀ n e,
          (warmInputs base h t lo i k).counts 1 x 0 0 0 0 n e = (dC x).counts 1 x 0 0 0 0 n e) ∧
        (∀ x, x < t.val+1+1-k → (warmInputs base h t lo i k).wild 1 ≠ 0 → ∀ y, y < t.val+1+1-k-x →
          ∀ c, c < (if y == 0 then 1 else 2) → ∀ z, z < t.val+1+1-k-x-y → ∀ e, e < (if z == 0 then 1 else 2) →
          ∀ n f, (warmInputs base h t lo i k).counts 1 x y z c e n f = (dC x).counts 1 x y z c e n f) ∧
        (∀ x, x < t.val+1+1-k → initialCell (t.val+1) i k (dC x) x ≤ ceilX x) ∧
        sumTo ceilX (t.val+1+1-k) ≤ ceil t b i k)
    (late : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → k < 10 →
      ∃ (dP dS : StripInputs) (ceil1 : ℕ → ℕ) (cap1 cap2 : ℕ),
        sumTo (stripCell (t.val+1) i k (warmInputs base h t lo i k) b) (min (t.val+1+1-k) (10-k)) =
          sumTo (stripCell (t.val+1) i k dP b) (min (t.val+1+1-k) (10-k)) ∧
        (∀ x, x < min (t.val+1+1-k) (10-k) → stripCell (t.val+1) i k dP b x ≤ ceil1 x) ∧
        sumTo ceil1 (min (t.val+1+1-k) (10-k)) ≤ cap1 ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 → b < 7 →
          (warmInputs base h t lo i k).menu b = dS.menu b ∧ (warmInputs base h t lo i k).lanes b = dS.lanes b ∧
          ∀ j, j < (t.val+1+1-k) - min (t.val+1+1-k) (10-k) →
            (warmInputs base h t lo i k).counts b (min (t.val+1+1-k) (10-k) + j) = dS.counts b (min (t.val+1+1-k) (10-k) + j)) ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 → b = 7 → ∀ j, j < (t.val+1+1-k) - min (t.val+1+1-k) (10-k) →
          (warmInputs base h t lo i k).first (min (t.val+1+1-k) (10-k) + j) = dS.first (min (t.val+1+1-k) (10-k) + j)) ∧
        ((warmInputs base h t lo i k).wild b ≠ 0 →
          sumTo (fun j => bareCell (t.val+1) i k dS b (min (t.val+1+1-k) (10-k) + j))
            ((t.val+1+1-k) - min (t.val+1+1-k) (10-k)) ≤ cap2) ∧
        cap1 + (warmInputs base h t lo i k).wild b * cap2 ≤ ceil t b i k)
    (tail : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → 10 ≤ k →
      (warmInputs base h t lo i k).wild b ≠ 0 →
      ∃ (ceilT : ℕ → ℕ) (capT : ℕ),
        (∀ j, j < t.val+1+1-k → bareCell (t.val+1) i k (warmInputs base h t lo i k) b j ≤ ceilT j) ∧
        sumTo ceilT (t.val+1+1-k) ≤ capT ∧ (warmInputs base h t lo i k).wild b * capT ≤ ceil t b i k) :
    ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k := by
  apply warmTrace_of_compact base h ceil
  · intro t lo b hb hb8 i k hk hb1
    obtain ⟨dC, ceilX, hr, hw, hm, hl, hroot, hcounts, hle, hsum⟩ := initial t lo b hb hb8 i k hk hb1
    exact ⟨dC, ceilX, fun x hx => initialCell_eq_fields (t.val+1) i k _ (dC x) x (hr x hx) (hw x hx) (hm x hx) (hl x hx)
      (hroot x hx) (hcounts x hx), hle, hsum⟩
  · exact late
  · intro t lo b hb hb8 i k hk hb1 hk10
    by_cases hz : (warmInputs base h t lo i k).wild b = 0
    · exact tail_witness_of_zero_wild (t.val+1) i k _ b _ hz
    · obtain ⟨cT, pT, h1, h2, hfin⟩ := tail t lo b hb hb8 i k hk hb1 hk10 hz
      exact ⟨cT, pT, fun _ => h1, fun _ => h2, hfin⟩

#print axioms warmTrace_of_fields
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
