import Uniform2754LightProductBank

/-! UNTESTED. A coefficient certificate is independent of the output
mask, key and split. Its proof mentions the front words only. -/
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

abbrev Panels := Fin 4 → ℕ → ℕ → ℕ → Coefficients

def PanelsOK (q : ℕ) (inc : Bool) (F : Front) (P : Panels) : Prop :=
  ∀ (d : Fin 4) k b D, k < 16 → d ∈ LightMaskList.maskOf k → b ≤ q → D ≤ b →
    Agrees (P d k b D) (frontTable q inc F d k b) D

def panelGroups (q : ℕ) (inc : Bool) (P : Panels) (G : Back) : GroupRows :=
  fun d k b v lim D j a => groupProduct q D j a (P d k b D)
    (backTable G (decide (duePop inc d k ≠ 0)) lim v a)

def panelBank (q : ℕ) (inc : Bool) (P : Panels) (G : Back) :=
  assemble q (fun s v p y c => directRank (2^500) s (LightMaskList.maskOf v) p y c)
    (panelGroups q inc P G)

theorem PanelsOK.certified_bank {q : ℕ} {inc : Bool} {F : Front} {G : Back} {P : Panels}
    (ok : PanelsOK q inc F P) (hf : FrontOK q inc F) (hg : BackOK q G) :
    Certified (panelBank q inc P G) q inc := by
  unfold panelBank
  refine certified_assemble q inc _ _ (by intros; rfl) ?_
  intro d k b v lim hk hd hb hv key D j a hD ha _
  have equal : panelGroups q inc P G d k b v lim D j a =
      groups q inc F G d k b v lim D j a :=
    (ok d k b D hk hd hb hD).product_eq q j a
      (backTable G (decide (duePop inc d k ≠ 0)) lim v a) (by omega)
  exact equal.trans (groups_eq hf hg d k b v lim hk hd hb hv key D j a hD ha)

#print axioms PanelsOK.certified_bank
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
