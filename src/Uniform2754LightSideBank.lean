import Uniform2754LightGroupPair
import Uniform2754LightSliceRanks
import Uniform2754LightNearInputs

/-! UNTESTED. At fixed load the back table is shared across owners,
input masks, incoming flags and budgets. The front table does not
depend on the output mask, lane limit or final split. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

/-- Owner, mask index, budget. -/
abbrev FrontRows := Fin 4 → ℕ → ℕ → Side

/-- Positive shift, limit, mask index, final split. -/
abbrev BackRows := Bool → ℕ → ℕ → ℕ → Side

def fromSides (q : ℕ) (inc : Bool) (F : FrontRows) (G : BackRows) : Bank :=
  assemble q sliceRanks fun d k b v lim D j a =>
    contraction q D j a (F d k b) (G (decide (duePop inc d k ≠ 0)) lim v a)

theorem certified_sides (q : ℕ) (inc : Bool) (hq : q ≤ 28) (F : FrontRows) (G : BackRows)
    (hf : ∀ (d : Fin 4) k b, k < 16 → d ∈ LightMaskList.maskOf k → b ≤ q →
      Covers (F d k b) (front q d b (LightMaskList.maskOf k) (duePop inc d k)) 0 b)
    (hg : ∀ shift lim v a, v < 16 → keyAllowed q (LightMaskList.maskOf v) lim → a ≤ q →
      Covers (G shift lim v a) (back q shift lim v a) a q) :
    Certified (fromSides q inc F G) q inc := by
  unfold fromSides
  refine certified_assemble q inc _ _ (sliceRanks_eq q hq) ?_
  intro d k b v lim hk hm hb hv key D j a hD ha _
  have fit : D+a ≤ q := by omega
  let r := duePop inc d k
  let sh := decide (r ≠ 0)
  have left : Covers (F d k b) (front q d b (LightMaskList.maskOf k) r) 0 D :=
    fun big z i l u => hf d k b hk hm hb big z i l (u.trans hD)
  have right : Covers (G sh lim v a) (back q sh lim v a) a (D+a) :=
    fun big z i l u => hg sh lim v a hv key (by omega) big z i l (u.trans fit)
  refine (contraction_congr q D j a _ _ _ _ left right).trans ?_
  have eq := pair_eq q d b (LightMaskList.maskOf k) (duePop inc d k) lim v D j a hv fit
  simpa only [sh, r, duePop_eq inc d k hk] using eq

#print axioms certified_sides
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
