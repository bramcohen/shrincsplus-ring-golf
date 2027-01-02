import Uniform2752S1bCheck
import Uniform2752RetainedFrontWalkFast
import Uniform2752RetainedFrontUnivMenuAll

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

/-- Add one `i`-layer's rounded `partialArr` contributions into the 168-slot accumulator `acc`. -/
noncomputable def addLayerArr (q r : Nat) (caps : List Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  let pArr := partialArr q r caps i
  let m := min i CUT
  let den := FAR * NEAR * T ^ i
  (List.range 8).foldl (fun a h =>
    if m ≤ h then
      (List.range 21).foldl (fun a' c =>
        let v := pArr.getD (21 * (h - m) + c) 0
        if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a
    else a) acc

private theorem modify_getD_eq (a : Array Nat) (idx k : Nat) (f : Nat → Nat)
    (hidx : idx < a.size) (hk : k < a.size) :
    (a.modify idx f).getD k 0 = if k = idx then f (a.getD k 0) else a.getD k 0 := by
  simp only [Array.getD, Array.size_modify, hidx, hk, dite_true, Array.getElem_modify]
  split <;> rename_i h
  · subst h; simp
  · simp [Ne.symm h]

private theorem addCols_size (pArr : Array Nat) (m den h : Nat) (cs : List Nat) (a : Array Nat) :
    (cs.foldl (fun a' c =>
      let v := pArr.getD (21 * (h - m) + c) 0
      if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a).size = a.size := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih a
    · rw [ih, Array.size_modify]

private theorem addCols_getD (pArr : Array Nat) (m den h : Nat) (hh : h < 8)
    (cs : List Nat) (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < 21)
    (a : Array Nat) (hsz : a.size = 168) (t : Nat) (ht : t < 168) :
    (cs.foldl (fun a' c =>
      let v := pArr.getD (21 * (h - m) + c) 0
      if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a).getD t 0 =
    a.getD t 0 +
      if t / 21 = h ∧ t % 21 ∈ cs then ceildiv (pArr.getD (21 * (h - m) + t % 21) 0) den else 0 := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hc21 : c < 21 := hlt c (List.mem_cons_self ..)
    have hlt' : ∀ x ∈ cs, x < 21 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hv : pArr.getD (21 * (h - m) + c) 0 = 0
    · simp only [hv, beq_self_eq_true, ↓reduceIte]
      rw [ih hnd' hlt' a hsz]
      by_cases hhit : t / 21 = h ∧ t % 21 = c
      · have hnot : ¬ (t / 21 = h ∧ t % 21 ∈ cs) := fun hx => hc_not (hhit.2 ▸ hx.2)
        have hcd0 : ceildiv 0 den = 0 := by unfold ceildiv; simp
        simp [hhit, hnot, hv, hcd0]
      · have hiff : (t / 21 = h ∧ t % 21 ∈ c :: cs) ↔ (t / 21 = h ∧ t % 21 ∈ cs) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hd, rfl | hm⟩
            · exact (hhit ⟨hd, rfl⟩).elim
            · exact ⟨hd, hm⟩
          · rintro ⟨hd, hm⟩; exact ⟨hd, Or.inr hm⟩
        simp [hiff]
    · have hne : (pArr.getD (21 * (h - m) + c) 0 == 0) = false := beq_false_of_ne hv
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hidx : 21 * h + c < a.size := by omega
      rw [ih hnd' hlt' _ (by rw [Array.size_modify]; exact hsz)]
      rw [modify_getD_eq a (21 * h + c) t _ hidx (by omega)]
      by_cases hteq : t = 21 * h + c
      · have hdiv : t / 21 = h := by omega
        have hmod : t % 21 = c := by omega
        have hnot : ¬ (t / 21 = h ∧ t % 21 ∈ cs) := fun hx => hc_not (hmod ▸ hx.2)
        simp [hteq, hdiv, hmod, hnot]
      · have hnot_hit : ¬ (t / 21 = h ∧ t % 21 = c) := by rintro ⟨hd, hm⟩; exact hteq (by omega)
        have hiff : (t / 21 = h ∧ t % 21 ∈ c :: cs) ↔ (t / 21 = h ∧ t % 21 ∈ cs) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hd, rfl | hm⟩
            · exact (hnot_hit ⟨hd, rfl⟩).elim
            · exact ⟨hd, hm⟩
          · rintro ⟨hd, hm⟩; exact ⟨hd, Or.inr hm⟩
        simp [hteq, hiff]

private theorem addRows_size (pArr : Array Nat) (m den : Nat) (hs : List Nat) (a : Array Nat) :
    (hs.foldl (fun a h =>
      if m ≤ h then
        (List.range 21).foldl (fun a' c =>
          let v := pArr.getD (21 * (h - m) + c) 0
          if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a
      else a) a).size = a.size := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih, addCols_size]
    · exact ih a

private theorem addRows_getD (pArr : Array Nat) (m den : Nat)
    (hs : List Nat) (hnd : hs.Nodup) (hlt : ∀ h ∈ hs, h < 8)
    (a : Array Nat) (hsz : a.size = 168) (t : Nat) (ht : t < 168) :
    (hs.foldl (fun a h =>
      if m ≤ h then
        (List.range 21).foldl (fun a' c =>
          let v := pArr.getD (21 * (h - m) + c) 0
          if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a
      else a) a).getD t 0 =
    a.getD t 0 +
      if t / 21 ∈ hs ∧ m ≤ t / 21 then ceildiv (pArr.getD (21 * (t / 21 - m) + t % 21) 0) den else 0 := by
  induction hs generalizing a with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨hh_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hh8 : h < 8 := hlt h (List.mem_cons_self ..)
    have hlt' : ∀ x ∈ hs, x < 8 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hmh : m ≤ h
    · rw [if_pos hmh]
      have hsz' : ((List.range 21).foldl (fun a' c =>
          let v := pArr.getD (21 * (h - m) + c) 0
          if v == 0 then a' else a'.modify (21 * h + c) (· + ceildiv v den)) a).size = 168 := by
        rw [addCols_size]; exact hsz
      rw [ih hnd' hlt' _ hsz']
      rw [addCols_getD pArr m den h hh8 (List.range 21) List.nodup_range
        (fun c hc => List.mem_range.mp hc) a hsz t ht]
      have hmod21 : t % 21 ∈ List.range 21 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
      by_cases hdiv : t / 21 = h
      · have hnot : ¬ (t / 21 ∈ hs ∧ m ≤ t / 21) := fun hx => hh_not (hdiv ▸ hx.1)
        simp [hdiv, hmod21, hmh, hnot]
      · have hiff : (t / 21 ∈ h :: hs ∧ m ≤ t / 21) ↔ (t / 21 ∈ hs ∧ m ≤ t / 21) := by
          simp [List.mem_cons, hdiv]
        simp [hdiv, hiff]
    · rw [if_neg hmh, ih hnd' hlt' a hsz]
      have hiff : (t / 21 ∈ h :: hs ∧ m ≤ t / 21) ↔ (t / 21 ∈ hs ∧ m ≤ t / 21) := by
        simp only [List.mem_cons]
        constructor
        · rintro ⟨rfl | hm, hle⟩
          · exact (hmh hle).elim
          · exact ⟨hm, hle⟩
        · rintro ⟨hm, hle⟩; exact ⟨Or.inr hm, hle⟩
      simp [hiff]

theorem addLayerArr_size (q r : Nat) (caps : List Nat) (i : Nat) (acc : Array Nat) :
    (addLayerArr q r caps i acc).size = acc.size :=
  addRows_size ..

theorem addLayerArr_getD (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34)
    (acc : Array Nat) (hsz : acc.size = 168) (h c : Nat) (hh : h < 8) (hc : c < 21) :
    (addLayerArr q r caps i acc).getD (21 * h + c) 0 =
      acc.getD (21 * h + c) 0 +
      if min i CUT ≤ h then ceildiv (partialRef q r caps i (h - min i CUT) c) (FAR * NEAR * T ^ i)
      else 0 := by
  unfold addLayerArr
  have ht : 21 * h + c < 168 := by omega
  rw [addRows_getD _ _ _ (List.range 8) List.nodup_range (fun x hx => List.mem_range.mp hx) acc hsz _ ht]
  have hdiv : (21 * h + c) / 21 = h := by omega
  have hmod : (21 * h + c) % 21 = c := by omega
  have hmem : h ∈ List.range 8 := List.mem_range.mpr hh
  simp only [hdiv, hmod, hmem, true_and]
  by_cases hm : min i CUT ≤ h
  · rw [if_pos hm, if_pos hm, partialArr_eq q r caps i hi (h - min i CUT) c (by omega) hc]
  · rw [if_neg hm, if_neg hm]

/-- Direct `168`-slot `Array Nat` total replacing `finalWordQ` + `safeRateQ`. -/
noncomputable def finalArrQ (q r : Nat) (caps : List Nat) : Array Nat :=
  (List.range (1 + min q 33)).foldl (fun acc i => addLayerArr q r caps i acc)
    (Array.replicate 168 0)

private theorem foldl_layers (q r : Nat) (caps : List Nat) :
    ∀ (is : List Nat), (∀ i ∈ is, i < 34) →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (h c : Nat), h < 8 → c < 21 →
        (is.foldl (fun a i => addLayerArr q r caps i a) acc).getD (21 * h + c) 0 =
          acc.getD (21 * h + c) 0 +
          (is.map fun i => if min i CUT ≤ h then
            ceildiv (partialRef q r caps i (h - min i CUT) c) (FAR * NEAR * T ^ i) else 0).sum
  | [], _, _, _, _, _, _, _ => by simp
  | i :: is, his, acc, hsz, h, c, hh, hc => by
    have hi : i < 34 := his i (List.mem_cons_self ..)
    have his' : ∀ x ∈ is, x < 34 := fun x hx => his x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsz' : (addLayerArr q r caps i acc).size = 168 := by rw [addLayerArr_size]; exact hsz
    rw [foldl_layers q r caps is his' _ hsz' h c hh hc,
      addLayerArr_getD q r caps i hi acc hsz h c hh hc, Nat.add_assoc]

theorem main_total_arr (q r : Nat) (caps : List Nat) (h c : Nat) (hh : h < 8) (hc : c < 21) :
    mainH q r caps h c = (finalArrQ q r caps).getD (21 * h + c) 0 := by
  have hsz : (Array.replicate 168 0).size = 168 := Array.size_replicate ..
  have ht : 21 * h + c < 168 := by omega
  have h0 : (Array.replicate 168 0).getD (21 * h + c) 0 = 0 := by simp [Array.getD, ht]
  unfold finalArrQ
  rw [foldl_layers q r caps (List.range (1 + min q 33))
    (fun i hi => by have := List.mem_range.mp hi; omega) (Array.replicate 168 0) hsz h c hh hc,
    h0, Nat.zero_add]
  rfl

def mainSuffixArr (W : Array Nat) (first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then W.getD (21 * h + (7 * f + z)) 0 else 0).sum

theorem extraMatUnivQ_eq (q r h col : Nat) (caps : List Nat) (hh : h < 8) (hcol : col < 21) :
    ((CheckFront.extraMatQ q r (menuTableOf caps univMenuAll)).getD col []).getD h 0 =
      ((List.range (MAXM + 1)).map fun m =>
        ceildiv (extraRef q r caps m h col) (FAR * NEAR * T ^ m)).sum := by
  simp only [CheckFront.extraMatQ, CheckFront.extraColVecQ, CheckFront.cellVecsQ,
    List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hcol, List.getElem?_range hh, Option.map_some, Option.getD_some]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hm6 : m < 6 := by
    have := List.mem_range.mp hm
    unfold MAXM at this
    omega
  rw [extraRef_eq_univMenu q r caps m h col hm6 hcol]
  by_cases hmh : m ≤ h
  · simp only [if_pos hmh, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hm6, Option.map_some, Option.getD_some]
    have hlt : h - m < CUT + 1 - m := by unfold CUT; omega
    have htv := totalVec_getD q r m (h - m)
      (((menuTableOf caps univMenuAll).getD col []).getD m []) hlt
    simp only [List.getD_eq_getElem?_getD] at htv
    exact htv
  · simp only [if_neg hmh]

theorem suffix_HRef_fast (q r first z h : Nat) (caps : List Nat)
    (K : Nat → Nat) (hK : capsOf q K = caps) (hz : z < 7) (hh : h < 8) :
    suffix first z (HRef q r (capsOf q K)) h =
      mainSuffixArr (finalArrQ q r caps) first z h +
      CheckFront.extraSuffixAtQ (CheckFront.extraMatQ q r (menuTableOf caps univMenuAll)) first z h := by
  rw [hK]
  unfold suffix HRef mainSuffixArr CheckFront.extraSuffixAtQ
  rw [← CheckFront.range3_ite_addQ]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  have hf3 : f < 3 := List.mem_range.mp hf
  have hc : 7 * f + z < 21 := by omega
  by_cases hff : first ≤ f
  · rw [if_pos hff, if_pos hff, main_total_arr q r caps h (7 * f + z) hh hc,
      extraMatUnivQ_eq q r h (7 * f + z) caps hh hc]
  · rw [if_neg hff, if_neg hff]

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

end

def loadRates32 (q : Nat) : List Nat :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22,23,24,25,34,35,36,37,38].map (· + q)

def loadSlotSpec32 (q : Nat) : List (Nat × Nat × Nat) :=
  [(1,2,81),(2,0,84),(2,1,82),(2,2,57),(3,0,60),(3,1,58),(3,2,0),(4,0,10),(4,1,63),(4,2,62),(5,0,7),(5,1,65),(5,2,64),(6,0,4),(6,1,2),(6,2,1),(7,0,13),(7,1,12),(7,2,11),(8,0,17),(8,1,16),(8,2,15),(9,0,23),(9,1,87),(9,2,86),(10,0,21),(10,1,20),(10,2,19),(11,0,32),(12,0,29),(13,0,27),(13,1,26),(13,2,25),(14,0,90),(14,1,89),(14,2,88),(15,0,68),(15,1,67),(15,2,66),(16,0,40),(17,0,37),(18,0,35),(18,1,34),(18,2,33),(21,0,93),(21,1,92),(21,2,91),(22,0,73),(22,1,72),(22,2,71),(23,0,48),(24,0,45),(25,0,43),(25,1,42),(25,2,41),(34,0,96),(34,1,95),(34,2,94),(35,0,78),(35,1,77),(35,2,76),(36,0,56),(37,0,53),(38,0,51),(38,1,50),(38,2,49)].map fun p => (p.1 + q, p.2.1, p.2.2)

def loadSlotOfEJ32 (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 => [
    [6,6,15,15,15,14,13,13,13,13,13,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [6,6,18,18,18,17,16,16,16,16,16,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [6,6,21,21,21,20,19,19,19,19,19,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [6,6,27,27,27,26,25,25,25,25,25,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [6,6,32,32,32,31,30,30,30,30,30,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [6,6,43,43,43,42,41,41,41,41,41,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [6,6,54,54,54,53,52,52,52,52,52,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [6,6,65,65,65,64,63,63,63,63,63,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]
  | 1 => [
    [3,3,6,6,5,4,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [3,3,9,9,8,7,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [3,3,12,12,11,10,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [3,3,18,18,17,16,22,22,22,22,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [3,3,27,27,26,25,29,29,29,29,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [3,3,38,38,37,36,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [3,3,49,49,48,47,51,51,51,51,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [3,3,60,60,59,58,62,62,62,62,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]
  | _ => [
    [0,0,3,2,1,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [0,0,6,5,4,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [0,0,9,8,7,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [0,0,15,14,13,22,22,22,22,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [0,0,24,23,22,29,29,29,29,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [0,0,35,34,33,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [0,0,46,45,44,51,51,51,51,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [0,0,57,56,55,62,62,62,62,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
