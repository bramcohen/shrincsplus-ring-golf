import Uniform2752S1bWire
import Uniform2752RetainedSelectionCheck
import Uniform2752RetainedTransportCheck
import Uniform2752RetainedFrontMenuBridge
import Uniform2752FrontSplit
import Uniform2752RetainedFeeWord

/-! Generic Boolean checkers and `eval%` codecs for S1b (`SelCheck`, `TransportCheck`,
`FrontRateCheck`, `FeeWord`, `Dated`), parameterized by `(k, q)` and `CellData`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Finset FirstCover Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandTransport
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked
open Uniform2752RetainedFrontWalk Uniform2752RetainedFrontMain
open Uniform2752FrontMenu Uniform2752FrontBuckets Uniform2752FrontTotal Uniform2752FrontSplit
open Uniform2752RetainedFrontMenuBridge
open Retained.Recorded (SelCheck)
open FirstCover.Tariff.Board (tables tables_cert nearReserve rootRate)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-! ### 1. Generic `SelCheck` over `CellData` -/

namespace CheckSel

def marks (D : CellData) (e j : ℕ) (b : Bool) (s : ℕ) (k : List ℕ) : ℕ :=
  SelCheck.prod8 fun i => D.donor e j b s (2 + i.val) ^ k.getD i.val 0

def rowTab (D : CellData) (tab : List (List ℕ × List (ℕ × List ℕ)))
    (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  let P := (D.price e j b).price s
  let Y := D.askY e j b s
  decide (D.dated e j b s * 2 ^ 97 ≤ P * D.donor e j b s 0) &&
  decide (D.dated e j b (s + 1) * 2 ^ 97 ≤ P * D.donor e j b s 1) &&
  tab.all fun entry =>
    if entry.1.sum = 0 then
      decide ((D.dated e j b s + D.dated e j b (s + 1)) * 2 ^ 128 + SelCheck.colN Y entry.2 ≤ P * 2 ^ 56)
    else
      decide (SelCheck.colN Y entry.2 * 2 ^ (88 + 25 * entry.1.sum) ≤
        P * marks D e j b s entry.1 * 2 ^ 144)

theorem units_cellQuote (D : CellData) (e j : ℕ) (b : Bool) (s : ℕ) (J : List ℕ) :
    Later.units (D.cellQuote e j b s) (Later.vector J) =
      (SelCheck.mono (D.askY e j b s) (SelCheck.expo J) : ℚ) / 65536 ^ (SelCheck.expo J).sum := by
  unfold Later.units CellData.cellQuote SelCheck.mono
  rw [SelCheck.prod8_eq, SelCheck.sum_expo]
  push_cast
  simp only [SelCheck.getD_expo, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

theorem term_le (D : CellData) (e j : ℕ) (b : Bool) (s : ℕ) (k : List ℕ) (hk : k.length = 8)
    (t : List ℕ × ℕ) (sm : (SelCheck.expo t.1).sum ≤ 4) (le : SelCheck.toCounts k ≤ Later.vector t.1) :
    (Later.ways (Later.peak (Later.vector t.1)) (Later.vector t.1) (SelCheck.toCounts k) : ℚ) *
      ((t.2 : ℚ) / TK.weight * Later.units (D.cellQuote e j b s) (Later.vector t.1)) ≤
      SelCheck.termQ (D.askY e j b s) k t := by
  have hl : SelCheck.leList k (SelCheck.expo t.1) = true := by
    refine SelCheck.leList_of k (SelCheck.expo t.1) (by simp [SelCheck.expo, hk]) fun i => ?_
    by_cases hi : i < 8
    · have := le ⟨i, hi⟩
      rw [← SelCheck.getD_expo] at this
      exact this
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp [SelCheck.expo]; omega)]
  unfold SelCheck.termQ SelCheck.coef
  rw [if_pos hl, units_cellQuote, SelCheck.weight_eq, ← SelCheck.waysFast_eq]
  apply le_of_eq
  have split : (2 : ℚ) ^ 144 = 2 ^ 80 * (65536 ^ (SelCheck.expo t.1).sum * 65536 ^ (4 - (SelCheck.expo t.1).sum)) := by
    rw [← pow_add, Nat.add_sub_cancel' sm]; norm_num
  rw [split]
  push_cast
  field_simp

theorem column_le {D : CellData} {q z u d : ℕ} {e j : ℕ} {b : Bool} {s : ℕ}
    (hs : SelCheck.small (Refresh.termList TK q z u d s) = true) (k : Later.Counts) :
    D.column q z u d e j b s k ≤
      (SelCheck.colN (D.askY e j b s) (SelCheck.entriesOf (Refresh.termList TK q z u d s) (List.ofFn k)) : ℚ) /
        2 ^ 144 := by
  unfold CellData.column
  rw [← SelCheck.sum_termQ]
  apply Later.majorant
  · intro t _
    unfold SelCheck.termQ
    split <;> positivity
  · intro t ht le
    have := term_le D e j b s (List.ofFn k) (by simp) t (SelCheck.small_mem hs t ht)
      (by rwa [SelCheck.toCounts_ofFn])
    rwa [SelCheck.toCounts_ofFn] at this

theorem units_alpha (D : CellData) (e j : ℕ) (b : Bool) (s : ℕ) (k : Later.Counts) :
    Later.units (fun i => D.alpha e j b s (2 + i.val)) k =
      (marks D e j b s (List.ofFn k) : ℚ) / 2 ^ (25 * (List.ofFn k).sum) := by
  unfold Later.units CellData.alpha marks
  rw [SelCheck.prod8_eq, List.sum_ofFn, pow_mul]
  push_cast
  simp only [SelCheck.getD_ofFn, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

theorem selection_of_rowTab {D : CellData} {q z u d : ℕ} {e j s : ℕ} {b : Bool}
    {tab : List (List ℕ × List (ℕ × List ℕ))}
    (htab : SelCheck.table (Refresh.termList TK q z u d s) = tab)
    (hsm : SelCheck.small (Refresh.termList TK q z u d s) = true)
    (hr : rowTab D tab e j b s = true) :
    D.Selection q z u d e j b s := by
  unfold rowTab at hr
  rw [Bool.and_eq_true, Bool.and_eq_true] at hr
  obtain ⟨⟨d0, d1⟩, all⟩ := hr
  have d0 := of_decide_eq_true d0
  have d1 := of_decide_eq_true d1
  rw [List.all_eq_true] at all
  let T := Refresh.termList TK q z u d s
  have mem_tab (k : Later.Counts) (hk : ∑ i, k i ≤ 4) :
      (List.ofFn k, SelCheck.entriesOf T (List.ofFn k)) ∈ tab := by
    rw [← htab, SelCheck.table]
    exact List.mem_map.mpr ⟨_, SelCheck.mem_comps 8 4 _ (by simp) (by rwa [List.sum_ofFn]), rfl⟩
  have hP : D.fee e j b s = ((D.price e j b).price s : ℚ) / 2 ^ 88 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := all _ (mem_tab 0 (by simp))
    have hz : (List.ofFn (0 : Later.Counts)).sum = 0 := by simp
    simp only [hz, ↓reduceIte] at h
    have h' := (Nat.cast_le (α := ℚ)).mpr (of_decide_eq_true h)
    push_cast at h'
    have c := column_le (D := D) (q := q) (z := z) (u := u) (d := d) (e := e) (j := j) (b := b) hsm 0
    unfold CellData.spot
    rw [hP]
    have key : (D.dated e j b s : ℚ) / 65536 + (D.dated e j b (s + 1) : ℚ) / 65536 +
        (SelCheck.colN (D.askY e j b s) (SelCheck.entriesOf T (List.ofFn 0)) : ℚ) / 2 ^ 144 ≤
        ((D.price e j b).price s : ℚ) / 2 ^ 88 := by
      calc (D.dated e j b s : ℚ) / 65536 + (D.dated e j b (s + 1) : ℚ) / 65536 +
            (SelCheck.colN (D.askY e j b s) (SelCheck.entriesOf T (List.ofFn 0)) : ℚ) / 2 ^ 144 =
            (((D.dated e j b s : ℚ) + D.dated e j b (s + 1)) * 2 ^ 128 +
              SelCheck.colN (D.askY e j b s) (SelCheck.entriesOf T (List.ofFn 0))) / 2 ^ 144 := by ring
        _ ≤ ((D.price e j b).price s : ℚ) * 2 ^ 56 / 2 ^ 144 :=
            div_le_div_of_nonneg_right h' (by positivity)
        _ = ((D.price e j b).price s : ℚ) / 2 ^ 88 := by ring
    linarith
  · unfold CellData.spot CellData.alpha
    rw [hP]
    have h' := (Nat.cast_le (α := ℚ)).mpr d0
    push_cast at h'
    calc (D.dated e j b s : ℚ) / 65536 = (D.dated e j b s : ℚ) * 2 ^ 97 / 2 ^ 113 := by ring
      _ ≤ ((D.price e j b).price s : ℚ) * D.donor e j b s 0 / 2 ^ 113 :=
          div_le_div_of_nonneg_right h' (by positivity)
      _ = ((D.price e j b).price s : ℚ) / 2 ^ 88 * ((D.donor e j b s 0 : ℚ) / 2 ^ 25) := by ring
  · unfold CellData.spot CellData.alpha
    rw [hP]
    have h' := (Nat.cast_le (α := ℚ)).mpr d1
    push_cast at h'
    calc (D.dated e j b (s + 1) : ℚ) / 65536 = (D.dated e j b (s + 1) : ℚ) * 2 ^ 97 / 2 ^ 113 := by ring
      _ ≤ ((D.price e j b).price s : ℚ) * D.donor e j b s 1 / 2 ^ 113 :=
          div_le_div_of_nonneg_right h' (by positivity)
      _ = ((D.price e j b).price s : ℚ) / 2 ^ 88 * ((D.donor e j b s 1 : ℚ) / 2 ^ 25) := by ring
  · intro k lo hi
    have h := all _ (mem_tab k hi)
    have nz : (List.ofFn k).sum ≠ 0 := by rw [List.sum_ofFn]; omega
    simp only [nz, ↓reduceIte] at h
    have h' := (Nat.cast_le (α := ℚ)).mpr (of_decide_eq_true h)
    push_cast at h'
    refine (column_le hsm k).trans ?_
    rw [hP, units_alpha, div_mul_div_comm, ← pow_add,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact h'

def rowsOk (k : Fin 3) (D : CellData) (tabOf : ℕ → List (List ℕ × List (ℕ × List ℕ)))
    (e : ℕ) (js : List ℕ) : Bool :=
  js.all fun j => [false, true].all fun b =>
    (b && decide (j < 5 - k.val)) ||
    (List.range 36).all fun s => !decide (j < s) || rowTab D (tabOf s) e j b s

theorem selection_of_rows {k : Fin 3} {q z u d : ℕ} {D : CellData}
    {tabOf : ℕ → List (List ℕ × List (ℕ × List ℕ))}
    (htab : ∀ s, s < 36 →
      SelCheck.table (Refresh.termList TK q z u d s) = tabOf s ∧
      SelCheck.small (Refresh.termList TK q z u d s) = true)
    {e : ℕ} {js : List ℕ} (h : rowsOk k D tabOf e js = true)
    {j : ℕ} (hj : j ∈ js) {b : Bool} (hb : FirstCover.supported k j b)
    {s : ℕ} (hjs : j < s) (hs : s < 36) :
    D.Selection q z u d e j b s := by
  unfold rowsOk at h
  rw [List.all_eq_true] at h
  have h1 := h j hj
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  have hb' : (b && decide (j < 5 - k.val)) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  have hall : (List.range 36).all (fun s => !decide (j < s) || rowTab D (tabOf s) e j b s) = true := by
    cases b
    · simpa [hb'] using h1.1
    · simpa [hb'] using h1.2
  have hs' := List.all_eq_true.mp hall s (List.mem_range.mpr hs)
  simp only [hjs, decide_true, Bool.not_true, Bool.false_or] at hs'
  obtain ⟨ht, hsm⟩ := htab s hs
  exact selection_of_rowTab ht hsm hs'

end CheckSel

/-! ### 2. Generic `TransportCheck` over `CellData` -/

namespace CheckTrans

def fastBill (k : Fin 3) (q : ℕ) (D : CellData) (e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) : ℚ :=
  Retained.Local.basicPrice (Event.width k) q s +
    (Retained.Local.exitPrice (Event.width k) e s g : ℚ) +
    nearReserve b j g s + rootRate b j g s +
    (fast (tables g) g (D.wireRows e j b s l f) : ℚ) / 2 ^ 25

theorem wireBill_le (k : Fin 3) (q : ℕ) (D : CellData) (e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) :
    D.wireBill k q e j b s l f g ≤ fastBill k q D e j b s l f g := by
  unfold CellData.wireBill fastBill CellData.wireCost
  gcongr
  exact Nat.cast_le.mpr (transport_le_fast (tables_cert g) (D.wireRows e j b s l f))

def specOk (k : Fin 3) (q : ℕ) (D : CellData) (e j : ℕ) (b : Bool) : Bool :=
  let first := 7 - k.val
  ((List.range (46 - first)).all fun t =>
    decide (fastBill k q D e j b (t + first) ((t + first) / 4) 7 false ≤
      (D.dated e j b (t + first) : ℚ) / 32)) &&
  ((List.range (44 - first)).all fun t => (List.finRange 4).all fun i =>
    decide (fastBill k q D e j b (t + first) ((t + first) / 4) (2 * i.val + 1) false ≤
      ((D.price e j b).arrive i (t + first) : ℚ) / 32)) &&
  ([false, true].all fun up =>
    decide (fastBill k q D e j b 44 11 (if up then 7 else 3) true ≤
      ((D.price e j b).guard up : ℚ)))

theorem spec_of {k : Fin 3} {q : ℕ} {D : CellData} {e j : ℕ} {b : Bool}
    (h : specOk k q D e j b = true) : D.TransportSpec k q e j b := by
  unfold specOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨ho, ha⟩, hg⟩ := h
  rw [List.all_eq_true] at ho ha hg
  have hk : k.val < 3 := k.isLt
  refine ⟨fun s lo hi => ?_, fun s lo hi i => ?_, fun up => ?_⟩
  · have := of_decide_eq_true (ho (s - (7 - k.val)) (List.mem_range.mpr (by omega)))
    rw [show s - (7 - k.val) + (7 - k.val) = s by omega] at this
    exact (wireBill_le ..).trans this
  · have h1 := ha (s - (7 - k.val)) (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have := of_decide_eq_true (h1 i (List.mem_finRange i))
    rw [show s - (7 - k.val) + (7 - k.val) = s by omega] at this
    exact (wireBill_le ..).trans this
  · have := of_decide_eq_true (hg up (by cases up <;> simp))
    exact (wireBill_le ..).trans this

def triplesOk (k : Fin 3) (q : ℕ) (D : CellData) (e : ℕ) (js : List ℕ) : Bool :=
  js.all fun j => [false, true].all fun b =>
    (b && decide (j < 5 - k.val)) || specOk k q D e j b

theorem spec_of_triples {k : Fin 3} {q : ℕ} {D : CellData} {e : ℕ} {js : List ℕ}
    (h : triplesOk k q D e js = true) {j : ℕ} (hj : j ∈ js)
    {b : Bool} (hb : FirstCover.supported k j b) : D.TransportSpec k q e j b := by
  unfold triplesOk at h
  rw [List.all_eq_true] at h
  have h1 := h j hj
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  have hb' : (b && decide (j < 5 - k.val)) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  apply spec_of
  cases b
  · simpa [hb'] using h1.1
  · simpa [hb'] using h1.2

end CheckTrans

/-! ### 3. Generic `FrontRateCheck` parameterized by `(q, caps, menuTable)` -/

namespace CheckFront

def computeMenuColQ (caps : List Nat) (cands : List (List Nat)) (col : Nat) : List (List Row) :=
  let tagged := (streamFrom cands col).map (tag keyCode)
  (List.range 6).map fun m => routedMenu caps m 14 tagged

def computeMenuShardQ (caps : List Nat) (c0 len : Nat) : List (List (List Row)) :=
  let cands := Uniform2752InteriorBandSieveProfileA.candidates
  (List.range' c0 len).map (computeMenuColQ caps cands)

def cellVecsQ (q r : Nat) (colMenus : List (List Row)) : List (List Nat) :=
  (List.range (MAXM + 1)).map fun m => totalVec q r m (colMenus.getD m [])

def extraColVecQ (q r : Nat) (colMenus : List (List Row)) : List Nat :=
  let vecs := cellVecsQ q r colMenus
  (List.range 8).map fun h =>
    ((List.range (MAXM + 1)).map fun m =>
      ceildiv (if m ≤ h then (vecs.getD m []).getD (h - m) 0 else 0)
        (FAR * NEAR * T ^ m)).sum

def extraMatQ (q r : Nat) (tab : List (List (List Row))) : List (List Nat) :=
  (List.range 21).map fun col => extraColVecQ q r (tab.getD col [])

theorem extraMatQ_eq (q r h col : Nat) (caps : List Nat) (tab : List (List (List Row)))
    (hcell : ∀ c m, c < 21 → m < 6 →
      (tab.getD c []).getD m [] = routedMenu caps m 14 ((stream c).map (tag keyCode)))
    (hh : h < 8) (hcol : col < 21) :
    ((extraMatQ q r tab).getD col []).getD h 0 =
      ((List.range (MAXM + 1)).map fun m =>
        ceildiv (extraRef q r caps m h col) (FAR * NEAR * T ^ m)).sum := by
  simp only [extraMatQ, extraColVecQ, cellVecsQ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hcol, List.getElem?_range hh, Option.map_some, Option.getD_some]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hm6 : m < 6 := by
    have := List.mem_range.mp hm
    unfold MAXM at this
    omega
  rw [extraRef_eq_routedMenu q r caps m h col]
  by_cases hmh : m ≤ h
  · simp only [if_pos hmh, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hm6, Option.map_some, Option.getD_some]
    have hc := hcell col m hcol hm6
    simp only [List.getD_eq_getElem?_getD] at hc
    rw [hc]
    have hlt : h - m < CUT + 1 - m := by unfold CUT; omega
    have htv := totalVec_getD q r m (h - m)
      (routedMenu caps m 14 ((stream col).map (tag keyCode))) hlt
    simp only [List.getD_eq_getElem?_getD] at htv
    rw [htv]
  · simp only [if_neg hmh]

noncomputable def roundedAtQ (q r : Nat) (caps : List Nat) (i t : Nat) : Nat :=
  termP i (partialW 320 q r caps i) (t / 21) (t % 21)

noncomputable def finalWordQ (q r : Nat) (caps : List Nat) : Nat :=
  ((List.range (1 + min q 33)).map fun i => packR 320 (roundedAtQ q r caps i) 168).sum

theorem total_roomQ (q r : Nat) (caps : List Nat) (t : Nat) :
    ((List.range (1 + min q 33)).map fun i => roundedAtQ q r caps i t).sum < 2 ^ 320 := by
  have bound (L : List Nat) :
      (L.map fun i => roundedAtQ q r caps i t).sum ≤ L.length * 2 ^ 314 := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons i L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_of_lt (Uniform2752FrontTotal.term_room _ _ _ _))
  have hlen : (List.range (1 + min q 33)).length ≤ 34 := by
    rw [List.length_range]; omega
  exact Nat.lt_of_le_of_lt
    ((bound (List.range (1 + min q 33))).trans (Nat.mul_le_mul_right _ hlen))
    (by decide)

theorem main_totalQ (q r : Nat) (caps : List Nat)
    (safe : ∀ i < 1 + min q 33, partialW 0 q r caps i < 2 ^ 320)
    (h c : Nat) (hh : h < 8) (hc : c < 21) :
    mainH q r caps h c = fieldAt 320 (finalWordQ q r caps) (21 * h + c) := by
  rw [finalWordQ, packR_sum 320 168 (roundedAtQ q r caps),
    field 168 320 _ (fun t _ => total_roomQ q r caps t) _ (by omega)]
  unfold mainH
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [roundedAtQ, show (21 * h + c) / 21 = h by omega, show (21 * h + c) % 21 = c by omega, termP]
  by_cases hm : min i CUT ≤ h
  · rw [if_pos hm, if_pos hm]
    have ht : 21 * (h - min i CUT) + c < 168 := by omega
    rw [partial_field 320 q r caps i (by omega) (safe i hi) _ ht,
      show (21 * (h - min i CUT) + c) / 21 = h - min i CUT by omega,
      show (21 * (h - min i CUT) + c) % 21 = c by omega]
  · rw [if_neg hm, if_neg hm]

def mainSuffixAtQ (W first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then fieldAt 320 W (21 * h + (7 * f + z)) else 0).sum

def extraSuffixAtQ (em : List (List Nat)) (first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then (em.getD (7 * f + z) []).getD h 0 else 0).sum

theorem range3_ite_addQ (first : Nat) (A B : Nat → Nat) :
    ((List.range 3).map fun f => if first ≤ f then A f + B f else 0).sum =
      ((List.range 3).map fun f => if first ≤ f then A f else 0).sum +
      ((List.range 3).map fun f => if first ≤ f then B f else 0).sum := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases h0 : first ≤ 0 <;> by_cases h1 : first ≤ 1 <;> by_cases h2 : first ≤ 2 <;>
    simp [h0, h1, h2] <;> omega

theorem suffix_HRefQ_eq (q r first z h : Nat) (caps : List Nat) (tab : List (List (List Row)))
    (hcell : ∀ c m, c < 21 → m < 6 →
      (tab.getD c []).getD m [] = routedMenu caps m 14 ((stream c).map (tag keyCode)))
    (safe : ∀ i < 1 + min q 33, partialW 0 q r caps i < 2 ^ 320)
    (K : Nat → Nat) (hK : capsOf q K = caps)
    (hz : z < 7) (hh : h < 8) :
    suffix first z (HRef q r (capsOf q K)) h =
      mainSuffixAtQ (finalWordQ q r caps) first z h +
      extraSuffixAtQ (extraMatQ q r tab) first z h := by
  rw [hK]
  unfold suffix HRef mainSuffixAtQ extraSuffixAtQ
  rw [← range3_ite_addQ]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  have hf3 : f < 3 := List.mem_range.mp hf
  have hc : 7 * f + z < 21 := by omega
  by_cases hff : first ≤ f
  · rw [if_pos hff, if_pos hff, main_totalQ q r caps safe h (7 * f + z) hh hc,
      extraMatQ_eq q r h (7 * f + z) caps tab hcell hh hc]
  · rw [if_neg hff, if_neg hff]

noncomputable def safeRateQ (q r : Nat) (caps : List Nat) : Bool :=
  (List.range (1 + min q 33)).all fun i => decide (partialW 0 q r caps i < 2 ^ 320)

theorem safe_of_safeRateQ (q r : Nat) (caps : List Nat) (h : safeRateQ q r caps = true) :
    ∀ i < 1 + min q 33, partialW 0 q r caps i < 2 ^ 320 := by
  intro i hi
  unfold safeRateQ at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

noncomputable def checkMainSlotsQ (slotSplits : List (List Splits)) (W : Nat)
    (slots : List (Nat × Nat)) : Bool :=
  slots.all fun p =>
    (List.range 7).all fun z =>
      let L := (slotSplits.getD p.1 []).getD z []
      covers L && testSide L (fun h x => decide (mainSuffixAtQ W p.2 z h ≤ x))

noncomputable def checkExtraSlotsQ (slotSplits : List (List Splits)) (em : List (List Nat))
    (slots : List (Nat × Nat × Nat)) : Bool :=
  slots.all fun p =>
    (List.range 7).all fun z =>
      let L := (slotSplits.getD p.1 []).getD z []
      let B := FirstCover.Rank.Packed.Raw.read p.2.2 225 z
      testSide L (fun h x => decide (x + extraSuffixAtQ em p.2.1 z h ≤ B))

theorem rate_slot_boundQ (q r : Nat) (caps : List Nat) (tab : List (List (List Row)))
    (slotSplits : List (List Splits))
    (hcell : ∀ c m, c < 21 → m < 6 →
      (tab.getD c []).getD m [] = routedMenu caps m 14 ((stream c).map (tag keyCode)))
    (hsafe : safeRateQ q r caps = true)
    (mSlots : List (Nat × Nat))
    (hmain : checkMainSlotsQ slotSplits (finalWordQ q r caps) mSlots = true)
    (eSlots : List (Nat × Nat × Nat))
    (hextra : checkExtraSlotsQ slotSplits (extraMatQ q r tab) eSlots = true)
    (s first frontW : Nat)
    (hm : (s, first) ∈ mSlots)
    (he : (s, first, frontW) ∈ eSlots)
    (hf : first < 3)
    (K : Nat → Nat) (hK : capsOf q K = caps)
    (z : Nat) (hz : z < 7) :
    ((sieveRef q r K).getD first []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read frontW 225 z := by
  unfold checkMainSlotsQ at hmain
  have hm1 := List.all_eq_true.mp hmain (s, first) hm
  have hm2 := List.all_eq_true.mp hm1 z (List.mem_range.mpr hz)
  rw [Bool.and_eq_true] at hm2
  obtain ⟨hcov, hleft⟩ := hm2
  unfold checkExtraSlotsQ at hextra
  have he1 := List.all_eq_true.mp hextra (s, first, frontW) he
  have hright := List.all_eq_true.mp he1 z (List.mem_range.mpr hz)
  have hbound := split_ok
    (mainSuffixAtQ (finalWordQ q r caps) first z)
    (extraSuffixAtQ (extraMatQ q r tab) first z)
    (FirstCover.Rank.Packed.Raw.read frontW 225 z)
    ((slotSplits.getD s []).getD z [])
    hcov hleft hright
  exact split_sieve q r first z (FirstCover.Rank.Packed.Raw.read frontW 225 z) K
    (mainSuffixAtQ (finalWordQ q r caps) first z)
    (extraSuffixAtQ (extraMatQ q r tab) first z)
    hf hz
    (fun h hh => Nat.le_of_eq (suffix_HRefQ_eq q r first z h caps tab hcell
      (safe_of_safeRateQ q r caps hsafe) K hK hz hh))
    hbound

end CheckFront

/-! ### 4. Generic `FeeWord` and `Dated` `eval%` decoders -/

namespace Codec

def decodeDateAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, z, base, prev =>
    let w := match (z >>> 1) % 4 with | 0 => 1 | 1 => 3 | 2 => 6 | _ => 12
    let r := (z >>> 3) % (1 <<< w)
    let mag := r / 2 + 1
    let inc := if z % 2 == 0 then 0 else if r % 2 == 0 then mag else 65536 - mag
    let d := (prev + inc) % 65536
    let tail := z >>> (if z % 2 == 0 then 1 else 3 + w)
    (base + d) % 65536 + 65536 * decodeDateAux n tail (base >>> 16) d

def decodeDate (z base : Nat) : Nat := decodeDateAux 46 z base 0

def readFront (data : Nat) : Nat := Id.run do
  let mut rest := data
  let mut result := 0
  for i in [:7] do
    let w := rest % 4
    let v := (rest >>> 2) % (1 <<< (224 - 16 * w))
    result := result + (v <<< (225 * i))
    rest := rest >>> (2 + 224 - 16 * w)
  return result

def laterRowQ (q c : Nat) : List (List Nat × Nat) :=
  (polynomial TK q c).map fun term =>
    let k := term.1
    let count := ((parts k).head?.map (·.2)).getD 0
    (k.map code, term.2 * 65536 ^ (4 - k.length) * count)

def priceRowQ (q c : Nat) (J : List Nat) : List (List Nat × Nat) :=
  (polynomial TK q c).filterMap fun term =>
    let k := term.1
    let hit := (parts k).find? fun p => p.1.map code == J
    hit.map fun p => (k.map code, term.2 * 65536 ^ (4 - k.length) * p.2)

def charges (P : Nat → Nat) (t : Nat) : List Nat :=
  (List.range 8).map fun i =>
    max 32 (max (P (t + 9 - i)) (if i = 0 then 0 else P (t + 10 - i)))

def polyAmount (y : List Nat) (row : List (List Nat × Nat)) : Nat :=
  row.foldl (fun a term =>
    a + term.1.foldl (fun r i => r * y.getD i 0) term.2) 0

def numeratorQ (cols : List (List (List Nat × Nat))) (colIdx : List Nat)
    (P : Nat → Nat) (t : Nat) (y : List Nat) : Nat :=
  (max 32 (P t) + max 32 (P (t + 1))) * 2 ^ 128 +
    polyAmount y (cols.getD (colIdx.getD t 0) [])

def laterFeeQ (cols : List (List (List Nat × Nat))) (colIdx : List Nat)
    (P : Nat → Nat) (t : Nat) : Nat :=
  Uniform2752DonorScale.roundUp (numeratorQ cols colIdx P t (charges P t)) (2 ^ 56)

def donorScaleQ (cols : List (List (List Nat × Nat)))
    (marked : List (List (List Nat × List (List Nat × Nat))))
    (colIdx : List Nat) (P : Nat → Nat) (t : Nat) : Nat :=
  let y := charges P t
  let h := numeratorQ cols colIdx P t y
  let shape : List Nat := [1, 2, 4, 8, 17, 42, 76, 250]
  (marked.getD (colIdx.getD t 0) []).foldl (fun a pair =>
    let g := pair.1.foldl (fun r i => r * (y.getD i 0 * shape.getD i 0)) 1
    let v := Uniform2752DonorScale.roundUp (polyAmount y pair.2) g
    let d := pair.1.length
    max a (Uniform2752InteriorBandPrice.root
      (Uniform2752DonorScale.roundUp (v * 2 ^ (45 * d)) h) d)) 0

def donorWordQ (cols : List (List (List Nat × Nat)))
    (marked : List (List (List Nat × List (List Nat × Nat))))
    (colIdx : List Nat) (minTriple : Nat)
    (P : Nat → Nat) (fees e j : Nat) (b : Bool) : Nat :=
  if e ∉ [1, 2, 3, 5, 8, 13, 20, 33] ∨ 36 ≤ j ∨ (j < minTriple ∧ b = true) then 0 else
    let scales := (List.range (35 - j)).foldr (fun u a =>
      donorScaleQ cols marked colIdx P (j + 1 + u) + (a <<< 27)) 0
    (List.range 360).foldr (fun n acc =>
      Uniform2752DonorScale.field P fees scales j (n / 10) (n % 10) + (acc <<< 26)) 0

def feeQ (cols : List (List (List Nat × Nat))) (colIdx : List Nat)
    (P : Nat → Nat) (j t : Nat) : Nat :=
  if t < j then max (P t) (P (t + 1)) * (if P t = 0 then 1 else 2) * 2 ^ 72
  else if t = j then 2 ^ 88
  else if t < 36 then laterFeeQ cols colIdx P t
  else
    let r := (List.range (44 - t)).foldl (fun a i => max a (P (t + 2 + i))) 0
    ((P t + P (t + 1)) <<< 72) + Uniform2752RetainedFeeWord.complete (44 - t) r

def readPricesQ (cols : List (List (List Nat × Nat))) (colIdx : List Nat)
    (P : Nat → Nat) (j : Nat) : Nat :=
  (List.range 44).foldr (fun t a => feeQ cols colIdx P j t + (a <<< 89)) 0

def readBlocksGuards (dict headers : Nat) (idx : Nat) : Nat × Nat :=
  let h := headers >>> (126 * idx)
  let guards := h % 65536
  let blocks := (List.range 10).foldl (fun a z =>
    let label := (h >>> (16 + 11 * z)) % 2048
    a + (((dict >>> (32 * label)) % 2 ^ 32) <<< (32 * (z + 1)))) 0
  (blocks, guards)

def caseIdx (minTriple j : Nat) (b : Bool) : Nat :=
  let u := min 35 j
  if u < minTriple then u else minTriple + 2 * (u - minTriple) + b.toNat

def readRawListQ (cols : List (List (List Nat × Nat))) (colIdx : List Nat)
    (dated : Nat → Nat → Bool → Nat → Nat) (dict headers : Nat)
    (minTriple e : Nat) : List (Nat × Nat × Nat) :=
  let ends : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]
  let ei := min 7 (ends.idxOf e)
  let nCases := minTriple + 2 * (36 - minTriple)
  (List.range nCases).map fun i =>
    let j := if i < minTriple then i else minTriple + (i - minTriple) / 2
    let b := decide (minTriple ≤ i ∧ (i - minTriple) % 2 = 1)
    let P := dated (ends[ei]?.getD 33) j b
    let prices := readPricesQ cols colIdx P j
    let bg := readBlocksGuards dict headers (ei * nCases + i)
    (bg.1, prices, bg.2)

end Codec

#print axioms CheckSel.selection_of_rows
#print axioms CheckTrans.spec_of_triples
#print axioms CheckFront.extraMatQ_eq
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
