import Uniform2752RetainedFrontWalkFast
import Uniform2752FrontSieveColumns
import Uniform2752RetainedFrontUnivMenuAll
import Uniform2752FrontSplit

/-! Shared front-sieve accumulator and suffix evaluation for the S1b and joint checkers. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
open Uniform2752InteriorBandSieveShortRef (MAXM capsOf)
open Uniform2752InteriorBandSieveUpperRef (T CUT ceildiv partialRef mainH extraRef HRef)
open Uniform2752RetainedFrontWalkFast (partialArr partialArr_eq)
open Uniform2752FrontSplit (suffix)
open Uniform2752RetainedFrontMenuBridge (totalVec_getD)
open Uniform2752RetainedFrontUniversalMenus (menuTableOf univMenuAll extraRef_eq_univMenu)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Fast.CheckFrontFast

noncomputable section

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
    (hk : k < a.size) :
    (a.modify idx f).getD k 0 = if k = idx then f (a.getD k 0) else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hk]
  by_cases heq : idx = k
  · subst idx
    simp
  · simp [heq, Ne.symm heq]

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
        have hcd0 : ceildiv 0 den = 0 := by
          cases den with
          | zero => rfl
          | succ d =>
            unfold ceildiv
            exact Nat.div_eq_of_lt (by omega)
        rw [if_neg hnot, if_pos ⟨hhit.1, List.mem_cons.mpr (Or.inl hhit.2)⟩,
          hhit.2, hv, hcd0]
      · have hiff : (t / 21 = h ∧ t % 21 ∈ c :: cs) ↔ (t / 21 = h ∧ t % 21 ∈ cs) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hd, rfl | hm⟩
            · exact (hhit ⟨hd, rfl⟩).elim
            · exact ⟨hd, hm⟩
          · rintro ⟨hd, hm⟩; exact ⟨hd, Or.inr hm⟩
        simp only [hiff]
    · have hne : (pArr.getD (21 * (h - m) + c) 0 == 0) = false := beq_false_of_ne hv
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd' hlt' _ (by rw [Array.size_modify]; exact hsz)]
      rw [modify_getD_eq a (21 * h + c) t _ (by omega)]
      by_cases hteq : t = 21 * h + c
      · have hdiv : t / 21 = h := by omega
        have hmod : t % 21 = c := by omega
        have hnot : ¬ (t / 21 = h ∧ t % 21 ∈ cs) := fun hx => hc_not (hmod ▸ hx.2)
        rw [if_pos hteq, if_neg hnot, if_pos ⟨hdiv, List.mem_cons.mpr (Or.inl hmod)⟩,
          Nat.add_zero, hmod]
      · have hnot_hit : ¬ (t / 21 = h ∧ t % 21 = c) := by rintro ⟨hd, hm⟩; exact hteq (by omega)
        have hiff : (t / 21 = h ∧ t % 21 ∈ c :: cs) ↔ (t / 21 = h ∧ t % 21 ∈ cs) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hd, rfl | hm⟩
            · exact (hnot_hit ⟨hd, rfl⟩).elim
            · exact ⟨hd, hm⟩
          · rintro ⟨hd, hm⟩; exact ⟨hd, Or.inr hm⟩
        simp only [if_neg hteq, hiff]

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
        have hhead : t / 21 ∈ h :: hs ∧ m ≤ t / 21 :=
          ⟨List.mem_cons.mpr (Or.inl hdiv), hdiv.symm ▸ hmh⟩
        rw [if_pos ⟨hdiv, hmod21⟩, if_neg hnot, if_pos hhead, Nat.add_zero, hdiv]
      · have hiff : (t / 21 ∈ h :: hs ∧ m ≤ t / 21) ↔ (t / 21 ∈ hs ∧ m ≤ t / 21) := by
          simp [List.mem_cons, hdiv]
        have hnot_col : ¬ (t / 21 = h ∧ t % 21 ∈ List.range 21) := fun ht => hdiv ht.1
        simp only [hiff, if_neg hnot_col, Nat.add_zero]
    · rw [if_neg hmh, ih hnd' hlt' a hsz]
      have hiff : (t / 21 ∈ h :: hs ∧ m ≤ t / 21) ↔ (t / 21 ∈ hs ∧ m ≤ t / 21) := by
        simp only [List.mem_cons]
        constructor
        · rintro ⟨rfl | hm, hle⟩
          · exact (hmh hle).elim
          · exact ⟨hm, hle⟩
        · rintro ⟨hm, hle⟩; exact ⟨Or.inr hm, hle⟩
      simp only [hiff]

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
  have getD_range {α : Type} (bound index : Nat) (hi : index < bound)
      (f : Nat → α) (fallback : α) :
      ((List.range bound).map f).getD index fallback = f index := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  simp only [CheckFront.extraMatQ, getD_range 21 col hcol, CheckFront.extraColVecQ,
    getD_range 8 h hh, CheckFront.cellVecsQ]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hmRange : m < MAXM + 1 := List.mem_range.mp hm
  have hm6 : m < 6 := hmRange
  rw [extraRef_eq_univMenu q r caps m h col hm6 hcol]
  by_cases hmh : m ≤ h
  · simp only [if_pos hmh, getD_range (MAXM + 1) m hmRange]
    have hlt : h - m < CUT + 1 - m := by unfold CUT; omega
    rw [totalVec_getD q r m (h - m)
      (((menuTableOf caps univMenuAll).getD col []).getD m []) hlt]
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

end

end Fast.CheckFrontFast

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
