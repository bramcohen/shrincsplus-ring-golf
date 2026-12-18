import Uniform2754ChainWarmProofTraceWildMatrix
import Uniform2754ChainWarmProofTraceWildTable
import Uniform2754ChainWarmProofTraceWildLink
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Fallback
open _root_.Uniform2754.Small.Packed (limb)

open WarmCore.Token

theorem priced {D : WarmCore.Cube} {M : WarmCore.Token.Ledger} (ok : WarmCore.Token.checked D M)
    {q : ℕ} (hq : q ≤ 28) :
    cellsOK q 26 (fromBook D) large (WarmCore.Token.packed M) ∧
    cellsOK q 26 (fromBook D) 1 (totalAt M) := by
  constructor
  · intro l n h t
    exact (cachedEq D l n _ _ (WarmCore.Token.receipt ok (h.trans hq) t)).1
  intro l n h t
  exact (cachedEq D l n _ _ (WarmCore.Token.receipt ok (h.trans hq) t)).2

theorem fromMatrix {D : WarmCore.Cube} {M : WarmCore.Token.Ledger} (ok : WarmCore.Token.checked D M)
    {q : ℕ} (hq : q ≤ 28) (v b w : ℕ → ℕ)
    (data : ∀ l ≤ q, v l = compiledRow q 26 (WarmCore.Token.packed M) l)
    (bound : ∀ l ≤ q, b l = compiledRow q 26 (totalAt M) l)
    (fits : weights q b w < large) (j : ℕ) (hj : j ≤ q) :
    limb large (weights q v w) j = projected q 26 (charges (fromBook D)) w j :=
  replayMatrix (assembled (priced ok hq).1 data) (assembled (priced ok hq).2 bound) w fits j hj

#print axioms fromMatrix
