import Uniform2754ChainWarmProofTraceChainTransfer
import Uniform2754ChainWarmProofTraceReady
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


namespace Forward.RoundedRates.Direct.Inverse
open WarmCore.Intake (Occupancy)
theorem emptyLast (V : Prices) (u q scale : ℕ) (W : ℕ → Occupancy)
    (hw : W 6 = fun _ _ _ _ _ _ _ => 0) (s : Marked)
    (hs : s ∈ (Fast.run V u q scale (Inverse.choose W) 6).retained) : False := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hs
  have ok : gateAt W q 0 (Forward.issue e) = true := (mem_filter.mp he).2.1
  have z := Inverse.chosen (W:=W) (q:=q) (s:=Forward.issue e) (by decide : 0 ≤ 6) ok
  rw [show 6-0=6 by decide,hw] at z
  exact (Nat.lt_irrefl 0) z

theorem report (q : ℕ) (v : ℕ → ℕ) (l : List ℕ) (h : (List.range (q+1)).map v = l)
    (k : ℕ) (hk : k ≤ q) : v k = l.getD k 0 := by
  subst l
  have hx : k < q+1 := Nat.lt_succ_of_le hk
  simp [List.getD,List.getElem?_map,List.getElem?_range hx]

#print axioms emptyLast
#print axioms report
