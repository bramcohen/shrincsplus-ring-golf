import Uniform2752RetainedFrontUnivMenuShard0
import Uniform2752RetainedFrontUnivMenuShard1
import Uniform2752RetainedFrontUnivMenuShard2

/-! Combines the 3 `q`-independent universal menu shards (`cols 0..20`) into
`univMenuAll` and connects `menuTableOf caps univMenuAll` directly to `extraRef`. -/
namespace Uniform2752RetainedFrontUniversalMenus
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752FrontMenu Uniform2752RetainedFrontMenuBridge
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def univMenuAll : List (List (List UnivRow)) :=
  univMenuShard0 ++ univMenuShard1 ++ univMenuShard2

theorem univMenuAll_eq :
    computeUnivShard 0 21 = univMenuAll := by
  unfold univMenuAll
  rw [← univMenuShard0_eq, ← univMenuShard1_eq, ← univMenuShard2_eq]
  unfold computeUnivShard
  rw [← List.map_append, ← List.map_append]
  have h1 : List.range' 0 7 ++ List.range' 7 7 = List.range' 0 14 := by decide
  have h2 : List.range' 0 14 ++ List.range' 14 7 = List.range' 0 21 := by decide
  rw [h1, h2]

theorem univMenuAll_cell (col m : Nat) (hcol : col < 21) (hm : m < 6) :
    (univMenuAll.getD col []).getD m [] =
      routedUniv m 14 ((stream col).map (tag keyCode)) := by
  rw [← univMenuAll_eq]
  unfold computeUnivShard computeUnivCol
  have hget1 : ((List.range' 0 21).map (computeUnivCol candidates)).getD col [] =
      computeUnivCol candidates col := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hcol]
    simp
  rw [hget1]
  unfold computeUnivCol
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp only [Option.map_some, Option.getD_some]
  rfl

theorem extraRef_eq_univMenu (q r : Nat) (caps : List Nat) (m h col : Nat)
    (hm : m < 6) (hcol : col < 21) :
    extraRef q r caps m h col =
      if m ≤ h then
        total (value q r m (h - m))
          (((menuTableOf caps univMenuAll).getD col []).getD m [])
      else 0 := by
  rw [extraRef_eq_projectRows]
  have hlen : univMenuAll.length = 21 := by
    rw [← univMenuAll_eq]; unfold computeUnivShard; simp
  have hlen2 : (univMenuAll.getD col []).length = 6 := by
    rw [← univMenuAll_eq]
    unfold computeUnivShard
    have hget1 : ((List.range' 0 21).map (computeUnivCol candidates)).getD col [] =
        computeUnivCol candidates col := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hcol]
      simp
    rw [hget1]
    unfold computeUnivCol
    simp
  have hcell : ((menuTableOf caps univMenuAll).getD col []).getD m [] =
      projectRows caps ((univMenuAll.getD col []).getD m []) := by
    unfold menuTableOf
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h1 : univMenuAll[col]? with
    | none =>
      exfalso
      exact Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h1) (hlen ▸ hcol)
    | some colRows =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      have hcolLen : colRows.length = 6 := by
        have : univMenuAll.getD col [] = colRows := by
          simp [List.getD_eq_getElem?_getD, h1]
        rwa [← this]
      cases h2 : colRows[m]? with
      | none =>
        exfalso
        exact Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h2) (hcolLen ▸ hm)
      | some rows =>
        simp
  rw [hcell, univMenuAll_cell col m hcol hm]

#print axioms univMenuAll_eq
#print axioms univMenuAll_cell
#print axioms extraRef_eq_univMenu
end Uniform2752RetainedFrontUniversalMenus
