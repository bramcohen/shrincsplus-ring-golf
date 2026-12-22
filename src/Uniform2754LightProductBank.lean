import Uniform2754LightShortProduct
import Uniform2754LightFastWords

/-! UNTESTED. The front coefficient table omits the output mask,
limit and column. Small cells also omit the side flags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open _root_.Uniform2754.Small.Packed (limb)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
namespace FeeArrays

open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace TicketWord

def productGroups (q : ℕ) (inc : Bool) (F : Front) (G : Back) : GroupRows :=
  fun d k b v lim D j a =>
    let left := frontTable q inc F d k b
    let right := backTable G (decide (duePop inc d k ≠ 0)) lim v a
    if D+a ≤ 12 then shortProduct q D j a (shortCoeff (left false) D) (right false)
    else groupProduct q D j a (coefficient left D) right

theorem productGroups_eq (q : ℕ) (inc : Bool) (F : Front) (G : Back)
    (d : Fin 4) (k b v lim D j a : ℕ) (hd : D+a ≤ q) :
    productGroups q inc F G d k b v lim D j a = groups q inc F G d k b v lim D j a := by
  simp only [productGroups, groups]
  split
  · rename_i small
    exact shortProduct_eq q D j a _ _ hd small
  · exact product_eq q D j a _ _ hd

def productBank (q : ℕ) (inc : Bool) (F : Front) (G : Back) :=
  assemble q (fun s v p y c => directRank (2^500) s (LightMaskList.maskOf v) p y c)
    (productGroups q inc F G)

theorem productCertified {q : ℕ} {inc : Bool} {F : Front} {G : Back}
    (hf : FrontOK q inc F) (hg : BackOK q G) :
    Certified (productBank q inc F G) q inc := by
  unfold productBank
  refine certified_assemble q inc _ _ (by intros; rfl) ?_
  intro d k b v lim hk hd hb hv key D j a hD ha _
  refine (productGroups_eq q inc F G d k b v lim D j a (by omega)).trans ?_
  exact groups_eq hf hg d k b v lim hk hd hb hv key D j a hD ha

theorem productFast (q : ℕ) (inc : Bool) (hq : q ≤ 28) :
    Certified (productBank q inc (fastFront q) (fastBack q)) q inc :=
  productCertified (fastFront_ok q inc hq) (fastBack_ok q)

#print axioms productFast
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
