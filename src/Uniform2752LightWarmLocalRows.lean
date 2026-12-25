import Uniform2752LightWarmLateTerminal
import Uniform2752LightRowLimitsTerminal
import Uniform2754LightFitLocalBound
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightWarmLocalRows`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightWarmLocalRows`. Original note: UNTESTED. The warm terminal from independent per-row certificates. -/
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

open _root_.Uniform2754.LightNumericBill (fitsRow fitsRow_local)
open _root_.Uniform2754.LightRootRead (pairedPacked)
open _root_.Uniform2754.LightRowPlan (Rows)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. `terminal_of_row_limits_at (A := A)` at `warmCuts` and `warmRestRows` with independent per-row certificates: every row `(t, b, i)` carries a
local payload `loc t b i` and local cap `lc t b i` with a verified `fitsRow`, and `fitsRow_local` moves it to the actual `receiptFields`
(prefix agreement at `b = 0`, one amount upper bound at `b > 0`, cap slack). The whole `computedReceipt` is never evaluated. -/
theorem terminal_of_local_rows_at (A : ℕ) (p : Fin 3 → ℕ → Menu) (h : WarmRest) (limits : Fin 28 → Rows) (caps : ℕ → ℕ)
    (loc : Fin 28 → ℕ → Fin 3 → Payload) (lc : Fin 28 → ℕ → Fin 3 → ℕ)
    (localfit : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      fitsRow pairedPacked (t.val+1) (loc t b i) b i (lc t b i) = true)
    (slack : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      lc t b i ≤ limits t b i)
    (hroot : ∀ t : Fin 28, 2 ≤ t.val → ∀ i : Fin 3, ∀ n, n < 36 →
      receiptFields base warmCuts (warmRestRows base h) p t i n = loc t 0 i i n)
    (hamount : ∀ t : Fin 28, 2 ≤ t.val → ∀ b, 0 < b → b < (if t.val+1 = 3 then 7 else 8) → ∀ i : Fin 3,
      receiptFields base warmCuts (warmRestRows base h) p t i (35+b) ≤ loc t b i i (35+b))
    (loads : ∀ t : Fin 28, 2 ≤ t.val →
      _root_.Uniform2754.LightRowPlan.total (t.val+1) (limits t) ≤ caps (t.val+1) * 10^6)
    (room : _root_.Uniform2754.LightNumericBill.receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_row_limits_at (A := A) base warmCuts (warmRestRows base h) p limits caps
    (fun t ht b hb i =>
      fitsRow_local pairedPacked (t.val+1) _ (loc t b i) b i (lc t b i) (limits t b i) (slack t ht b hb i)
        (fun hb0 n hn => by subst hb0; exact hroot t ht i n hn)
        (fun hb0 => hamount t ht b hb0 hb i) (localfit t ht b hb i))
    loads room

#print axioms terminal_of_local_rows_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

