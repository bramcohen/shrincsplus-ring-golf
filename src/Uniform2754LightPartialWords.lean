import Uniform2754LightProductBank

/-! UNTESTED. Install a checked word for an expensive row without
generating the rest of the table. Missing rows use the scalar path. -/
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

abbrev FrontCache := Fin 4 → ℕ → ℕ → ℕ → Bool → ℕ → Option TicketWord
abbrev BackCache := Bool → ℕ → ℕ → Bool → ℕ → Option TicketWord

def fillFront (q : ℕ) (C : FrontCache) : Front :=
  fun d k b μ big n =>
    match C d k b μ big n with
    | some z => z
    | none => fastFront q d k b μ big n

def fillBack (q : ℕ) (C : BackCache) : Back :=
  fun shift lim v big n =>
    match C shift lim v big n with
    | some z => z
    | none => fastBack q shift lim v big n

theorem fillFront_ok (q : ℕ) (inc : Bool) (hq : q ≤ 28) (C : FrontCache)
    (checked : ∀ d k b μ big n z, C d k b μ big n = some z →
      z.Valid (frontStream q d k b μ big n) n) : FrontOK q inc (fillFront q C) := by
  simp only [FrontOK]
  intro d k b hk hm hb t ht big n hn small
  unfold fillFront
  split
  · rename_i z h
    exact checked _ _ _ _ _ _ z h
  · exact fastFront_ok q inc hq d k b hk hm hb t ht big n hn small

theorem fillBack_ok (q : ℕ) (C : BackCache)
    (checked : ∀ shift lim v big n z, C shift lim v big n = some z →
      z.Valid (backStream q shift lim v big n) n) : BackOK q (fillBack q C) := by
  intro shift lim v hv key big n hn small
  unfold fillBack
  split
  · rename_i z h
    exact checked _ _ _ _ _ z h
  · exact fastBack_ok q shift lim v hv key big n hn small

#print axioms fillFront_ok
#print axioms fillBack_ok
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
