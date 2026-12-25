import Uniform2752LightWarmLocalRows
import Uniform2752LightFitWarmRoot
import Uniform2752LightFitDirectCeil
import Uniform2752LightLoadReceipts
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightFitWarmPaid` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. The warm terminal from the root checks and the per-strip trace bounds. -/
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

open _root_.Uniform2754.LightNumericBill (fitsRow rootFields traceSum)
open _root_.Uniform2754.LightCost (sumTo)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (Rows)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The warm terminal with the flight-independent root checks and the per-strip trace bounds: `terminal_of_local_rows_at (A := A)` with the root
premise from `warmRoot_of_fields` and, at later loads, the amount premise from `receiptFields_amount_le` (trace sum ceilings of `directFamily`
at `q = t.val + 1` summing to the local amount). Load three keeps its own root and amount premises. -/
theorem terminal_of_warm_paid_at (A : ℕ) (p : Fin 3 → ℕ → Menu) (h : WarmRest) (limits : Fin 28 → Rows) (caps : ℕ → ℕ)
    (loc : Fin 28 → ℕ → Fin 3 → Payload) (lc : Fin 28 → ℕ → Fin 3 → ℕ)
    (localfit : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (loc t b i) b i (lc t b i) = true)
    (slack : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      lc t b i ≤ limits t b i)
    (third : ∀ t : Fin 28, t.val = 2 → ∀ i : Fin 3, ∀ n, n < 36 →
      receiptFields base warmCuts (warmRestRows base h) p t i n = loc t 0 i i n)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ i : Fin 3, ∀ n, n < 36 →
      rootFields (rawFields (base t)) (fittedTiles base warmCuts t).hits i n = loc t 0 i i n)
    (amount3 : ∀ t : Fin 28, t.val = 2 → ∀ b, 0 < b → b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      receiptFields base warmCuts (warmRestRows base h) p t i (35+b) ≤ loc t b i i (35+b))
    (ceil : Fin 28 → ℕ → Fin 3 → ℕ → ℕ)
    (trace : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k)
    (total : ∀ t : Fin 28, 3 ≤ t.val → ∀ b, 0 < b → b < 8 → ∀ i : Fin 3,
      sumTo (ceil t b i) (t.val+1+1) ≤ loc t b i i (35+b))
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : _root_.Uniform2754.LightNumericBill.receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  refine terminal_of_local_rows_at (A := A) base p h limits caps loc lc localfit slack
    (warmRoot_of_fields base p h loc third later) ?_ loads room
  intro t ht b hb hb8 i
  by_cases h2 : t.val = 2
  · exact amount3 t h2 b hb (by rw [if_pos (by omega)] at hb8 ⊢; exact hb8) i
  · have h3 : 3 ≤ t.val := by omega
    rw [if_neg (by omega)] at hb8
    exact receiptFields_amount_le base warmCuts (warmRestRows base h) p t h3 b hb i (ceil t b i) (loc t b i i (35+b))
      (trace t h3 b hb hb8 i) (total t h3 b hb hb8 i)

#print axioms terminal_of_warm_paid_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

