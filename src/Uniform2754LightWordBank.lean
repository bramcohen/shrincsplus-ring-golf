import Uniform2754LightFrontWords
import Uniform2754LightBackWords

/-! UNTESTED. Direct ranks remain unchanged. The two group inputs
can be materialized separately or computed by the reference functions. -/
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

def groups (q : ℕ) (inc : Bool) (F : Front) (G : Back) : GroupRows :=
  fun d k b v lim D j a =>
    contraction q D j a (frontTable q inc F d k b)
      (backTable G (decide (duePop inc d k ≠ 0)) lim v a)

theorem groups_eq {q : ℕ} {inc : Bool} {F : Front} {G : Back}
    (hf : FrontOK q inc F) (hg : BackOK q G)
    (d : Fin 4) (k b v lim : ℕ) (hk : k < 16) (hd : d ∈ LightMaskList.maskOf k)
    (hb : b ≤ q) (hv : v < 16) (key : keyAllowed q (LightMaskList.maskOf v) lim)
    (D j a : ℕ) (hD : D ≤ b) (ha : a ≤ q-b) :
    let m := LightMaskList.maskOf k
    let w := LightMaskList.maskOf v
    let r := (Partial.due inc d m).card
    groups q inc F G d k b v lim D j a =
      if r = 0 then integerGroup q d b lim m w D j a else integerGroupG r q d b lim m w D j a := by
  let sh := decide (duePop inc d k ≠ 0)
  have l := hf.covers_all d k b hk hd hb
  have r := hg.covers_all sh lim v a hv key
  have fit : D+a ≤ q := by omega
  have e := contraction_congr q D j a (frontTable q inc F d k b) (backTable G sh lim v a)
    (front q d b (LightMaskList.maskOf k) (duePop inc d k)) (back q sh lim v a)
    (fun big n i low high => l big n i low (high.trans hD))
    (fun big n i low high => r big n i low (high.trans fit))
  refine e.trans ?_
  simpa only [sh, duePop_eq inc d k hk] using
    pair_eq q d b (LightMaskList.maskOf k) (duePop inc d k) lim v D j a hv fit

def bank (q : ℕ) (inc : Bool) (F : Front) (G : Back) :=
  assemble q (fun s v p y c => directRank (2^500) s (LightMaskList.maskOf v) p y c)
    (groups q inc F G)

theorem certified {q : ℕ} {inc : Bool} {F : Front} {G : Back}
    (hf : FrontOK q inc F) (hg : BackOK q G) : Certified (bank q inc F G) q inc := by
  unfold bank
  refine certified_assemble q inc _ _ (by intros; rfl) ?_
  intro d k b v lim hk hd hb hv key D j a hD ha _
  exact groups_eq hf hg d k b v lim hk hd hb hv key D j a hD ha

theorem reference (q : ℕ) (inc : Bool) :
    Certified (bank q inc (computeFront q) (computeBack q)) q inc :=
  certified (computeFront_ok q inc) (computeBack_ok q)

#print axioms reference
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
