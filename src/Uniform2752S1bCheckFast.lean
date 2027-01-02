import Uniform2752S1bCheck
import Uniform2752RetainedFrontSieveFast

/-!
`C5+.1` + `C5+.2` fast hoisted load-slab checkers for S1b (`q ∈ 29..45`, all 3 widths `k : Fin 3`):
- `CheckFrontFast`: `168`-slot `Array Nat` `finalArrQ` (`partialArr`, zero `safeRate`) +
  `univMenuAll` (`menuTableOf caps`, zero per-load `MenuShard` files) in 1 hoisted `decide +kernel` decl/load.
- `CheckSelFast`: in-memory `SelCheck.table` across `s < 36` in 1 hoisted `decide +kernel` decl/load
  (zero `SelTab` files).
- `CheckTransFast`: all `3 × 8 = 24` `(k, e)` `triplesOk` in 1 hoisted `decide +kernel` decl/load.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
open Finset FirstCover Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandTransport
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked
open Uniform2752RetainedFrontWalk Uniform2752RetainedFrontWalkFast
open Uniform2752RetainedFrontMain
open Uniform2752FrontMenu Uniform2752FrontBuckets Uniform2752FrontTotal Uniform2752FrontSplit
open Uniform2752RetainedFrontMenuBridge Uniform2752RetainedFrontUniversalMenus
open Retained.Recorded (SelCheck)
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open _root_.Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-! ### 1. `CheckFrontFast`: `168`-slot `Array Nat` `finalArrQ` + `univMenuAll` -/

namespace CheckFrontFast

/-- Hoisted per-load front-sieve checker (`C5+.1` + `C5+.2`):
projects `univMenuAll` ONCE via `menuTableOf caps` and checks all rates of load `q`
in a single `decide +kernel` declaration (zero `safeRate`, zero per-load `MenuShard`s). -/
noncomputable def checkFrontLoad (q : Nat) (caps : List Nat)
    (slotSplits : List (List Splits))
    (rates : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat))) : Bool :=
  let tab := menuTableOf caps univMenuAll
  rates.all fun entry =>
    let r := entry.1
    let W := finalArrQ q r caps
    let em := CheckFront.extraMatQ q r tab
    (entry.2.1.all fun p =>
      (List.range 7).all fun z =>
        let L := (slotSplits.getD p.1 []).getD z []
        covers L && testSide L (fun h x => decide (mainSuffixArr W p.2 z h ≤ x))) &&
    CheckFront.checkExtraSlotsQ slotSplits em entry.2.2

theorem rate_slot_bound_fast (q : Nat) (caps : List Nat)
    (slotSplits : List (List Splits))
    (rates : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)))
    (hok : checkFrontLoad q caps slotSplits rates = true)
    (r : Nat) (mSlots : List (Nat × Nat)) (eSlots : List (Nat × Nat × Nat))
    (hmem : (r, mSlots, eSlots) ∈ rates)
    (s first frontW : Nat)
    (hm : (s, first) ∈ mSlots) (he : (s, first, frontW) ∈ eSlots)
    (hf : first < 3) (K : Nat → Nat) (hK : capsOf q K = caps)
    (z : Nat) (hz : z < 7) :
    ((sieveRef q r K).getD first []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read frontW 225 z := by
  unfold checkFrontLoad at hok
  have h1 := List.all_eq_true.mp hok (r, mSlots, eSlots) hmem
  rw [Bool.and_eq_true] at h1
  obtain ⟨hmain, hextra⟩ := h1
  have hm1 := List.all_eq_true.mp hmain (s, first) hm
  have hm2 := List.all_eq_true.mp hm1 z (List.mem_range.mpr hz)
  rw [Bool.and_eq_true] at hm2
  obtain ⟨hcov, hleft⟩ := hm2
  unfold CheckFront.checkExtraSlotsQ at hextra
  have he1 := List.all_eq_true.mp hextra (s, first, frontW) he
  have hright := List.all_eq_true.mp he1 z (List.mem_range.mpr hz)
  have hbound := split_ok
    (mainSuffixArr (finalArrQ q r caps) first z)
    (CheckFront.extraSuffixAtQ (CheckFront.extraMatQ q r (menuTableOf caps univMenuAll)) first z)
    (FirstCover.Rank.Packed.Raw.read frontW 225 z)
    ((slotSplits.getD s []).getD z [])
    hcov hleft hright
  exact split_sieve q r first z (FirstCover.Rank.Packed.Raw.read frontW 225 z) K
    (mainSuffixArr (finalArrQ q r caps) first z)
    (CheckFront.extraSuffixAtQ (CheckFront.extraMatQ q r (menuTableOf caps univMenuAll)) first z)
    hf hz
    (fun h hh => Nat.le_of_eq (suffix_HRef_fast q r first z h caps K hK hz hh))
    hbound

end CheckFrontFast

/-! ### 2. `CheckSelFast`: hoisted 1-decl selection check per load `q` (zero `SelTab` files) -/

namespace CheckSelFast

def checkSelLoad (q z u d : ℕ) (D : Fin 3 → CellData) (ends : List ℕ) : Bool :=
  let tabs := (List.range 36).map fun s => SelCheck.table (Refresh.termList TK q z u d s)
  ((List.range 36).all fun s => SelCheck.small (Refresh.termList TK q z u d s)) &&
  (List.finRange 3).all fun k =>
    ends.all fun e =>
      CheckSel.rowsOk k (D k) (fun s => tabs.getD s []) e (List.range 36)

theorem selection_of_load {q z u d : ℕ} {D : Fin 3 → CellData} {ends : List ℕ}
    (hok : checkSelLoad q z u d D ends = true)
    (k : Fin 3) {e : ℕ} (he : e ∈ ends) {j : ℕ} (hj : j < 36)
    {b : Bool} (hb : FirstCover.supported k j b)
    {s : ℕ} (hjs : j < s) (hs : s < 36) :
    (D k).Selection q z u d e j b s := by
  unfold checkSelLoad at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hsm, hall⟩ := hok
  have hk := List.all_eq_true.mp hall k (List.mem_finRange k)
  have he' := List.all_eq_true.mp hk e he
  refine CheckSel.selection_of_rows ?_ he' (List.mem_range.mpr hj) hb hjs hs
  intro s' hs'
  refine ⟨?_, List.all_eq_true.mp hsm s' (List.mem_range.mpr hs')⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs',
    Option.map_some, Option.getD_some]

end CheckSelFast

/-! ### 3. `CheckTransFast`: hoisted 1-decl transport check per load `q` -/

namespace CheckTransFast

def checkTransLoad (q : ℕ) (D : Fin 3 → CellData) (ends : List ℕ) : Bool :=
  (List.finRange 3).all fun k =>
    ends.all fun e =>
      CheckTrans.triplesOk k q (D k) e (List.range 36)

theorem transport_of_load {q : ℕ} {D : Fin 3 → CellData} {ends : List ℕ}
    (hok : checkTransLoad q D ends = true)
    (k : Fin 3) {e : ℕ} (he : e ∈ ends) {j : ℕ} (hj : j < 36)
    {b : Bool} (hb : FirstCover.supported k j b) :
    (D k).TransportSpec k q e j b := by
  unfold checkTransLoad at hok
  have hk := List.all_eq_true.mp hok k (List.mem_finRange k)
  have he' := List.all_eq_true.mp hk e he
  exact CheckTrans.spec_of_triples he' (List.mem_range.mpr hj) hb

end CheckTransFast

/-! ### 4. `CheckConcreteFast`: hoisted 1-decl concrete budget, side, and cap check per load `q` -/

namespace CheckConcreteFast
open FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b Retained.Compact
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort

def checkConcreteLoad (q : ℕ) (D : Fin 3 → CellData)
    (early middle : Fin 3 → List Item) (ends : List ℕ) : Bool :=
  (List.finRange 3).all fun k =>
    let bud := fun j => if j < 26 then early k else middle k
    decide (W k q * ((total (early k) : ℚ) / denom k q + spillS (Event.width k) q) ≤ firstPrice k q) &&
    decide (W k q * ((total (middle k) : ℚ) / denom k q) ≤ midPrice k q) &&
    ends.all fun e =>
      (List.range 36).all fun j =>
        [false, true].all fun b =>
          (b && decide (j < 5 - k.val)) ||
          ((D k).sideCheck e j b &&
           decide (Valid8 ((D k).rates e j b)) &&
           decide (sharedQuoteK k q ((D k).rates e j b) j true e ≤ units e j b (bud j) +
             if e = 1 then 0 else sharedQuoteK k q ((D k).rates e j b) j false (past (fourth k q) e)))

theorem concrete_of_load {q : ℕ} {D : Fin 3 → CellData}
    {early middle : Fin 3 → List Item} {ends : List ℕ}
    (hok : checkConcreteLoad q D early middle ends = true) (k : Fin 3) :
    (W k q * ((total (early k) : ℚ) / denom k q + spillS (Event.width k) q) ≤ firstPrice k q) ∧
    (W k q * ((total (middle k) : ℚ) / denom k q) ≤ midPrice k q) ∧
    (∀ e ∈ ends, ∀ j < 36, ∀ b, FirstCover.supported k j b →
      (D k).sideCheck e j b = true ∧
      Valid8 ((D k).rates e j b) ∧
      sharedQuoteK k q ((D k).rates e j b) j true e ≤
        units e j b (if j < 26 then early k else middle k) +
          if e = 1 then 0 else sharedQuoteK k q ((D k).rates e j b) j false (past (fourth k q) e)) := by
  unfold checkConcreteLoad at hok
  have hk := List.all_eq_true.mp hok k (List.mem_finRange k)
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  obtain ⟨⟨he_cap, hm_cap⟩, hall⟩ := hk
  refine ⟨of_decide_eq_true he_cap, of_decide_eq_true hm_cap, fun e he j hj b hb => ?_⟩
  have h1 := List.all_eq_true.mp hall e he
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
  have hb' : (b && decide (j < 5 - k.val)) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  have h3 : ((D k).sideCheck e j b &&
      decide (Valid8 ((D k).rates e j b)) &&
      decide (sharedQuoteK k q ((D k).rates e j b) j true e ≤
        units e j b (if j < 26 then early k else middle k) +
          if e = 1 then 0 else sharedQuoteK k q ((D k).rates e j b) j false (past (fourth k q) e))) = true := by
    cases b
    · simpa [hb'] using h2.1
    · simpa [hb'] using h2.2
  rw [Bool.and_eq_true, Bool.and_eq_true] at h3
  exact ⟨h3.1.1, of_decide_eq_true h3.1.2, of_decide_eq_true h3.2⟩

end CheckConcreteFast

/-! ### 4. Parameterized load-slab assembly (factors all 17 `Uniform2752S1bLoad*` proofs) -/

namespace CheckLoadFast
open Finset FirstCover FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b Retained.Compact
open Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b

def endpointsList : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]

private def idxSlots : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | _, [] => []
  | i, (r, f, w) :: rest => (i, r, f, w) :: idxSlots (i + 1) rest

def buildRateSpecs (rates : List Nat) (slotTable : List (Nat × Nat × Nat)) :
    List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  let indexed := idxSlots 0 slotTable
  rates.map fun r =>
    let grp := indexed.filter fun p => p.2.1 == r
    (r, grp.map fun p => (p.1, p.2.2.1), grp.map fun p => (p.1, p.2.2.1, p.2.2.2))

def slotsMatchRates (slotTable : List (Nat × Nat × Nat))
    (rates : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat))) : Bool :=
  (List.range slotTable.length).all fun s =>
    let entry := slotTable.getD s (0, 0, 0)
    decide (entry.2.1 < 3) &&
    rates.any fun re =>
      decide (re.1 = entry.1) &&
      re.2.1.contains (s, entry.2.1) &&
      re.2.2.contains (s, entry.2.1, entry.2.2)

theorem slot_bound_of_match (q : Nat) (caps : List Nat)
    (slotSplits : List (List Splits))
    (slotTable : List (Nat × Nat × Nat))
    (rates : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)))
    (hok : CheckFrontFast.checkFrontLoad q caps slotSplits rates = true)
    (hmatch : slotsMatchRates slotTable rates = true)
    (K : Nat → Nat) (hK : capsOf q K = caps)
    (s : Nat) (hs : s < slotTable.length) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef q entry.1 K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  unfold slotsMatchRates at hmatch
  have h1 := List.all_eq_true.mp hmatch s (List.mem_range.mpr hs)
  rw [Bool.and_eq_true] at h1
  obtain ⟨hf, hany⟩ := h1
  rcases List.any_eq_true.mp hany with ⟨⟨r, mSlots, eSlots⟩, hmem, hcond⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
  obtain ⟨⟨hr, hm⟩, he⟩ := hcond
  have hreq : r = (slotTable.getD s (0, 0, 0)).1 := of_decide_eq_true hr
  dsimp only
  rw [← hreq]
  exact CheckFrontFast.rate_slot_bound_fast q caps slotSplits rates hok r mSlots eSlots hmem
    s (slotTable.getD s (0, 0, 0)).2.1 (slotTable.getD s (0, 0, 0)).2.2
    (List.contains_iff_mem.mp hm) (List.contains_iff_mem.mp he)
    (of_decide_eq_true hf) K hK z hz

def checkDispatchLoad (q : Nat) (D : Fin 3 → CellData)
    (slotTable : List (Nat × Nat × Nat)) (slotOfEJ : Fin 3 → List (List Nat)) : Bool :=
  (List.finRange 3).all fun k =>
    (List.range 8).all fun ei =>
      let e := endpointsList.getD ei 0
      (List.range 36).all fun j =>
        let s := ((slotOfEJ k).getD ei []).getD j 0
        let entry := slotTable.getD s (0, 0, 0)
        decide (s < slotTable.length) &&
        decide (entry.1 = (D k).firstRate e j false) &&
        decide (entry.2.1 = min (6 - k.val - j) 2) &&
        decide (entry.2.2 = ((D k).rates e j false).fronts) &&
        (!(decide (5 - k.val ≤ j)) ||
          (List.range 7).all fun z =>
            decide ((upperRef q ((D k).firstRate e j true) (6 - k.val - j) true (fun _ => 0)).getD z 0 ≤
              FirstCover.Rank.Packed.Raw.read ((D k).rates e j true).fronts 225 z))

private theorem endpoints_mem_of_eq {k : Fin 3} {q e : ℕ}
    (hEq : MiddleBand.endpoints false (fourth k q) = ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ))
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) : e ∈ endpointsList := by
  rw [hEq] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tables_of_load {q z u d : ℕ} {K : ℕ → ℕ} {capsQ : List ℕ}
    {slotSplits : List (List Splits)}
    {slotTable : List (Nat × Nat × Nat)}
    {rates : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat))}
    {slotOfEJ : Fin 3 → List (List ℕ)}
    {D : Fin 3 → CellData} {early middle : Fin 3 → List Item}
    (hK : capsOf q K = capsQ)
    (hwave : Wave.valid q z)
    (hbook : Wave.Cyclic.Book q z u d)
    (hwords : ∀ s < 36, Sieve.Later.Words.complete TK q ((Wave.coverage q z u d).getD s 0) = true)
    (hfront : CheckFrontFast.checkFrontLoad q capsQ slotSplits rates = true)
    (hsel : CheckSelFast.checkSelLoad q z u d D endpointsList = true)
    (htrans : CheckTransFast.checkTransLoad q D endpointsList = true)
    (hcd : (CheckConcreteFast.checkConcreteLoad q D early middle endpointsList &&
      slotsMatchRates slotTable rates) &&
      checkDispatchLoad q D slotTable slotOfEJ = true)
    (k : Fin 3)
    (hend : MiddleBand.endpoints false (fourth k q) = ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ)) :
    (D k).Tables k q z u d (early k) (middle k) := by
  have h1 := Bool.and_eq_true_iff.mp hcd
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hconc := CheckConcreteFast.concrete_of_load h2.1 k
  have hmatch := h2.2
  have hdisp := h1.2
  refine
    { wave_valid := hwave
      cyclic_book := hbook
      words := hwords
      side := fun e he j hj b hb => (hconc.2.2 e (endpoints_mem_of_eq hend he) j hj b hb).1
      front := fun e he j hj b hb => ?_
      middle := fun e he j hj b hb s hjs hs =>
        CheckSelFast.selection_of_load hsel k (endpoints_mem_of_eq hend he) hj hb hjs hs
      transport := fun e he j hj b hb =>
        CheckTransFast.transport_of_load htrans k (endpoints_mem_of_eq hend he) hj hb
      budget_early := fun e he j hj b hb => by
        have hc := hconc.2.2 e (endpoints_mem_of_eq hend he) j (hj.trans (by decide)) b hb
        simpa [hj] using And.intro hc.2.1 hc.2.2
      budget_middle := fun e he j hlo hhi b hb => by
        have hc := hconc.2.2 e (endpoints_mem_of_eq hend he) j hhi b hb
        have hn : ¬ j < 26 := by omega
        simpa [hn] using And.intro hc.2.1 hc.2.2
      early_cap := hconc.1
      middle_cap := hconc.2.1 }
  intro i
  have hm := endpoints_mem_of_eq hend he
  rcases List.mem_iff_getElem.mp hm with ⟨ei, hei8, rfl⟩
  have hd1 := List.all_eq_true.mp hdisp k (List.mem_finRange k)
  have hd2 := List.all_eq_true.mp hd1 ei (List.mem_range.mpr hei8)
  have hd3 := List.all_eq_true.mp hd2 j (List.mem_range.mpr hj)
  have heEq : endpointsList.getD ei 0 = endpointsList[ei] := by
    simp [List.getD_eq_getElem?_getD, hei8]
  rw [heEq] at hd3
  simp only [Bool.and_eq_true] at hd3
  obtain ⟨⟨⟨⟨hs, hr⟩, hf⟩, hfw⟩, htrue⟩ := hd3
  change (upperRef q ((D k).firstRate endpointsList[ei] j b) (6 - k.val - j) b K).getD i.val 0 ≤
    FirstCover.Rank.Packed.Raw.read ((D k).rates endpointsList[ei] j b).fronts 225 i.val
  cases b
  · have hsb := slot_bound_of_match q capsQ slotSplits slotTable rates hfront hmatch K hK
      (((slotOfEJ k).getD ei []).getD j 0) (of_decide_eq_true hs) i.val i.isLt
    dsimp only at hsb
    rw [of_decide_eq_true hr, of_decide_eq_true hf, of_decide_eq_true hfw] at hsb
    simpa [upperRef] using hsb
  · have hjlo : 5 - k.val ≤ j := by
      unfold FirstCover.supported at hb
      simp at hb; omega
    simp only [hjlo, decide_true, Bool.not_true, Bool.false_or] at htrue
    exact of_decide_eq_true (List.all_eq_true.mp htrue i.val (List.mem_range.mpr i.isLt))

end CheckLoadFast

#print axioms CheckFrontFast.main_total_arr
#print axioms CheckFrontFast.rate_slot_bound_fast
#print axioms CheckSelFast.selection_of_load
#print axioms CheckTransFast.transport_of_load
#print axioms CheckConcreteFast.concrete_of_load
#print axioms CheckLoadFast.tables_of_load
end

namespace CheckLoadFast

def b90c (ch : Char) : Nat :=
  let v := ch.toNat
  if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37

def decRLERow : List Char → List Nat
  | v :: c :: rest => List.replicate (b90c c) (b90c v) ++ decRLERow rest
  | _ => []

def decRLE (s : String) : List (List Nat) :=
  (s.splitOn "!").map fun r => decRLERow r.toList

def decSpecAux : List Char → List (Nat × Nat × Nat)
  | a :: b :: c :: rest =>
    let bv := b90c b
    (b90c a, bv / 2, (bv % 2) * 90 + b90c c) :: decSpecAux rest
  | _ => []

def decSpec (s : String) : List (Nat × Nat × Nat) := decSpecAux s.toList

end CheckLoadFast
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
