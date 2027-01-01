import Uniform2752FrontSplit
import Uniform2752RetainedArithmetic
import Uniform2752RetainedFrontSplits
import Uniform2752RetainedFrontMenuShard0
import Uniform2752RetainedFrontMenuShard1
import Uniform2752RetainedFrontMenuShard2
import Uniform2752RetainedFrontMenuShard3
import Uniform2752RetainedFrontMenuShard4

/-! Shared rate-checker assembly for `Recorded.Tables.front` (`RetainedTablesFront2752` §3).
Combines the 5 `eval%` / `decide +kernel` menu shards into the 21-column `menuTable`, proves
`extraMat_eq` via `totalVec_getD` and `extraRef_eq_routedMenu`, and provides `rate_slot_bound`
connecting `safeRate`, `checkMainSlots`, and `checkExtraSlots` to `sieveRef` via `split_ok` and
`split_sieve`. -/

namespace Uniform2752RetainedFrontRateCheck
open Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked
open Uniform2752RetainedFrontWalk
open Uniform2752RetainedFrontMain
open Uniform2752FrontMenu
open Uniform2752FrontBuckets
open Uniform2752FrontTotal
open Uniform2752FrontSplit
open Uniform2752RetainedFrontSplits
open Uniform2752RetainedFrontMenuBridge
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
set_option autoImplicit false

noncomputable def menuTable : List (List (List Row)) :=
  menuShard0 ++ menuShard1 ++ menuShard2 ++ menuShard3 ++ menuShard4

theorem menuTable_all :
    menuTable = (List.range 21).map (computeMenuCol candidates) := by
  unfold menuTable
  rw [← menuShard0_eq, ← menuShard1_eq, ← menuShard2_eq, ← menuShard3_eq, ← menuShard4_eq]
  unfold computeMenuShard
  simp only [← List.map_append]
  exact congrArg (List.map (computeMenuCol candidates)) (by decide)

theorem menuTable_cell (col m : Nat) (hcol : col < 21) (hm : m < 6) :
    (menuTable.getD col []).getD m [] =
      routedMenu caps29 m 14 ((stream col).map (tag keyCode)) := by
  rw [menuTable_all]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hcol, Option.map_some, Option.getD_some,
    computeMenuCol, List.getElem?_range hm]
  rfl

def cellVecs (r : Nat) (cells : List (List Row)) : List (List Nat) :=
  (List.range 6).map fun m => totalVec 29 r m (cells.getD m [])

def extraColVec (r : Nat) (cells : List (List Row)) : List Nat :=
  let vecs := cellVecs r cells
  (List.range 8).map fun h =>
    ((List.range (MAXM + 1)).map fun m =>
      ceildiv (if m ≤ h then (vecs.getD m []).getD (h - m) 0 else 0)
        (FAR * NEAR * T ^ m)).sum

def extraMat (r : Nat) (tab : List (List (List Row))) : List (List Nat) :=
  (List.range 21).map fun col => extraColVec r (tab.getD col [])

theorem extraMat_eq (r h col : Nat) (hh : h < 8) (hcol : col < 21) :
    ((extraMat r menuTable).getD col []).getD h 0 =
      ((List.range (MAXM + 1)).map fun m =>
        ceildiv (extraRef 29 r caps29 m h col) (FAR * NEAR * T ^ m)).sum := by
  simp only [extraMat, extraColVec, cellVecs, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hcol, List.getElem?_range hh, Option.map_some, Option.getD_some]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hm6 : m < 6 := by
    have := List.mem_range.mp hm
    unfold MAXM at this
    omega
  rw [extraRef_eq_routedMenu 29 r caps29 m h col]
  by_cases hmh : m ≤ h
  · simp only [if_pos hmh, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hm6, Option.map_some, Option.getD_some]
    have hcell := menuTable_cell col m hcol hm6
    simp only [List.getD_eq_getElem?_getD] at hcell
    rw [hcell]
    have hlt : h - m < CUT + 1 - m := by unfold CUT; omega
    have htv := totalVec_getD 29 r m (h - m)
      (routedMenu caps29 m 14 ((stream col).map (tag keyCode))) hlt
    simp only [List.getD_eq_getElem?_getD] at htv
    rw [htv]
  · simp only [if_neg hmh]

def mainSuffixAt (W first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then fieldAt 320 W (21 * h + (7 * f + z)) else 0).sum

def extraSuffixAt (em : List (List Nat)) (first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then (em.getD (7 * f + z) []).getD h 0 else 0).sum

theorem range3_ite_add (first : Nat) (A B : Nat → Nat) :
    ((List.range 3).map fun f => if first ≤ f then A f + B f else 0).sum =
      ((List.range 3).map fun f => if first ≤ f then A f else 0).sum +
      ((List.range 3).map fun f => if first ≤ f then B f else 0).sum := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases h0 : first ≤ 0 <;> by_cases h1 : first ≤ 1 <;> by_cases h2 : first ≤ 2 <;>
    simp [h0, h1, h2] <;> omega

theorem suffix_HRef_eq (r first z h : Nat)
    (safe : ∀ i < 30, partialW 0 29 r caps29 i < 2 ^ 320)
    (K : Nat → Nat) (hK : capsOf 29 K = caps29)
    (hz : z < 7) (hh : h < 8) :
    suffix first z (HRef 29 r (capsOf 29 K)) h =
      mainSuffixAt (finalWord r) first z h + extraSuffixAt (extraMat r menuTable) first z h := by
  rw [hK]
  unfold suffix HRef mainSuffixAt extraSuffixAt
  rw [← range3_ite_add]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  have hf3 : f < 3 := List.mem_range.mp hf
  have hc : 7 * f + z < 21 := by omega
  by_cases hff : first ≤ f
  · rw [if_pos hff, if_pos hff, main_total r safe h (7 * f + z) hh hc,
      extraMat_eq r h (7 * f + z) hh hc]
  · rw [if_neg hff, if_neg hff]

noncomputable def safeRate (r : Nat) : Bool :=
  (List.range 30).all fun i => decide (partialW 0 29 r caps29 i < 2 ^ 320)

theorem safe_of_safeRate (r : Nat) (h : safeRate r = true) :
    ∀ i < 30, partialW 0 29 r caps29 i < 2 ^ 320 := by
  intro i hi
  unfold safeRate at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

noncomputable def checkMainSlots (W : Nat) (slots : List (Nat × Nat)) : Bool :=
  slots.all fun p =>
    (List.range 7).all fun z =>
      let L := (slotSplits.getD p.1 []).getD z []
      covers L && testSide L (fun h x => decide (mainSuffixAt W p.2 z h ≤ x))

noncomputable def checkExtraSlots (em : List (List Nat)) (slots : List (Nat × Nat × Nat)) : Bool :=
  slots.all fun p =>
    (List.range 7).all fun z =>
      let L := (slotSplits.getD p.1 []).getD z []
      let B := FirstCover.Rank.Packed.Raw.read p.2.2 225 z
      testSide L (fun h x => decide (x + extraSuffixAt em p.2.1 z h ≤ B))

theorem rate_slot_bound (r : Nat)
    (hsafe : safeRate r = true)
    (mSlots : List (Nat × Nat))
    (hmain : checkMainSlots (finalWord r) mSlots = true)
    (eSlots : List (Nat × Nat × Nat))
    (hextra : checkExtraSlots (extraMat r menuTable) eSlots = true)
    (s first frontW : Nat)
    (hm : (s, first) ∈ mSlots)
    (he : (s, first, frontW) ∈ eSlots)
    (hf : first < 3)
    (K : Nat → Nat) (hK : capsOf 29 K = caps29)
    (z : Nat) (hz : z < 7) :
    ((sieveRef 29 r K).getD first []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read frontW 225 z := by
  unfold checkMainSlots at hmain
  have hm1 := List.all_eq_true.mp hmain (s, first) hm
  have hm2 := List.all_eq_true.mp hm1 z (List.mem_range.mpr hz)
  rw [Bool.and_eq_true] at hm2
  obtain ⟨hcov, hleft⟩ := hm2
  unfold checkExtraSlots at hextra
  have he1 := List.all_eq_true.mp hextra (s, first, frontW) he
  have hright := List.all_eq_true.mp he1 z (List.mem_range.mpr hz)
  have hbound := split_ok
    (mainSuffixAt (finalWord r) first z)
    (extraSuffixAt (extraMat r menuTable) first z)
    (FirstCover.Rank.Packed.Raw.read frontW 225 z)
    ((slotSplits.getD s []).getD z [])
    hcov hleft hright
  exact split_sieve 29 r first z (FirstCover.Rank.Packed.Raw.read frontW 225 z) K
    (mainSuffixAt (finalWord r) first z)
    (extraSuffixAt (extraMat r menuTable) first z)
    hf hz
    (fun h hh => Nat.le_of_eq (suffix_HRef_eq r first z h (safe_of_safeRate r hsafe) K hK hz hh))
    hbound

#print axioms menuTable_cell
#print axioms extraMat_eq
#print axioms suffix_HRef_eq
#print axioms rate_slot_bound

end Uniform2752RetainedFrontRateCheck
