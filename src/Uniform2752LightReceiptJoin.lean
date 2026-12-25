import Uniform2752LightFitThreePaid
import Uniform2752LightCompactReceipt
import Uniform2754LightStripWidthSplit
import Uniform2752LightFitWarmPaid
import Uniform2752LightLoadReceipts
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightReceiptJoin` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. The initial and later independent certificates joined to the dutyPrice bound. -/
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

open _root_.Uniform2754.LightNumericBill (Payload fitsRow rootFields traceSum StripInputs initialCell stripCell bareCell)
open _root_.Uniform2754.LightRootRead (pairedPacked)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The join of the initial and later independent certificates with the existing `dutyPrice` bound: `terminal_of_warm_paid_at (A := A)` with its load three
interface from the raw root fields (`third_of_raw`) and the initial trace amounts (`amount3_of_trace`), and its per-`k` trace premise from compact
witnesses (`warmTrace_of_compact`). The numerical obligations stay explicit premises: the local row certificates `localfit`, the slacks, the totals
`total`, the loads and the receipt check `room`. -/
theorem terminal_of_joined_at (A : ℕ) (p : Fin 3 → ℕ → Menu) (h : WarmRest) (limits : Fin 28 → _root_.Uniform2754.LightRowPlan.Rows) (caps : ℕ → ℕ)
    (loc : Fin 28 → ℕ → Fin 3 → Payload) (lc : Fin 28 → ℕ → Fin 3 → ℕ)
    (localfit : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (loc t b i) b i (lc t b i) = true)
    (slack : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      lc t b i ≤ limits t b i)
    (rawThree : ∀ t : Fin 28, t.val = 2 → ∀ i : Fin 3, ∀ n, n < 36 →
      rootFields (rawFields (FittedLoad.neutralMenu p)) (FittedLoad.foldedHits (FittedLoad.neutralMenu p)) i n = loc t 0 i i n)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ i : Fin 3, ∀ n, n < 36 →
      rootFields (rawFields (base t)) (fittedTiles base warmCuts t).hits i n = loc t 0 i i n)
    (amountThree : ∀ t : Fin 28, t.val = 2 → ∀ b, 0 < b → b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      traceAmount (FittedLoad.neutralMenu p) (FittedLoad.foldedTags (FittedLoad.neutralMenu p)) threeRows b i ≤ loc t b i i (35+b))
    (ceil : Fin 28 → ℕ → Fin 3 → ℕ → ℕ)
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
        (warmInputs base h t lo i k).wild b * capT ≤ ceil t b i k)
    (total : ∀ t : Fin 28, 3 ≤ t.val → ∀ b, 0 < b → b < 8 → ∀ i : Fin 3,
      _root_.Uniform2754.LightCost.sumTo (ceil t b i) (t.val+1+1) ≤ loc t b i i (35+b))
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : _root_.Uniform2754.LightNumericBill.receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_warm_paid_at (A := A) base p h limits caps loc lc localfit slack
    (third_of_raw base warmCuts (warmRestRows base h) p loc rawThree) later
    (amount3_of_trace base warmCuts (warmRestRows base h) p loc amountThree) ceil
    (warmTrace_of_compact base h ceil initial late tail) total loads room

#print axioms terminal_of_joined_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

