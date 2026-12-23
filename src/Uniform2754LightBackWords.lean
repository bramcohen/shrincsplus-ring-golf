import Uniform2754LightTicketWord

/-! UNTESTED. The back word has no split index. A word at size n
supplies every ticket with both indices at most n. -/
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

namespace TicketWord

def backStream (q : ℕ) (shift : Bool) (lim v : ℕ) (big : Bool) (n : ℕ) :=
  let k := indexLimit v lim
  let m := LightMaskList.maskOf v
  if shift then BatchMenu.ShiftWords.back n q k m big else BatchMenu.back n q k m big

abbrev Back := Bool → ℕ → ℕ → Rows

def backTable (Z : Back) : BackRows :=
  fun shift lim v a => decode (Z shift lim v) a

def BackOK (q : ℕ) (Z : Back) : Prop :=
  ∀ shift lim v, v < 16 → keyAllowed q (LightMaskList.maskOf v) lim →
    ∀ big n, n ≤ q → (big = false → n ≤ 12) →
      (Z shift lim v big n).Valid (backStream q shift lim v big n) n

theorem BackOK.covers_all {q : ℕ} {Z : Back} (ok : BackOK q Z)
    (shift : Bool) (lim v a : ℕ) (hv : v < 16)
    (key : keyAllowed q (LightMaskList.maskOf v) lim) :
    FeeArrays.Covers (backTable Z shift lim v a) (back q shift lim v a) a q := by
  have valid := fun big n (_ : a ≤ n) => ok shift lim v hv key big n
  let k := indexLimit v lim
  let m := LightMaskList.maskOf v
  cases shift
  · exact covers _ a q (backStream q false lim v) (fun big => finalRows q k m big)
      (fun big n => BatchMenu.backOk n q k m big) valid
  · exact covers _ a q (backStream q true lim v) (fun big => finalRows4 q k m big)
      (fun big n => BatchMenu.ShiftWords.backOk n q k m big) valid

def computeBack (q : ℕ) : Back :=
  fun shift lim v big n => compute (backStream q shift lim v big n) n

theorem computeBack_ok (q : ℕ) : BackOK q (computeBack q) := by
  intro shift lim v _ _ big n _ _
  exact compute_valid (backStream q shift lim v big n) n

#print axioms BackOK.covers_all
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
