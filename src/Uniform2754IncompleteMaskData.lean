import Uniform2754IncompleteSlotEval
import Uniform2754IncompleteSlotMarks28
import Uniform2754IncompleteSlotRoots
/-!
The mask tables of the Incomplete suffix at load 28: checks, statement and generator
(judeallred-f1, CH40b).

For one cut `b`, penalty `pen` and good flag, the data are

* `ST`: the 4 × 30 slot tables, slot `i + 1` with `p` older names, rows `j ≤ 29 - p`;
* `MT`: the 30 × 16 mask tables, `a` names in the word and failure mask `m`, rows `j ≤ 29 - a`.

`stChk` checks a row of `ST` against `slotTab` of the certified roots (`slotPartC certs`) and
bounds its digits; `mtChk` checks the 16 masks at one `a`: the empty mask is `oneT`, and each
other mask `m` is one `mask_step` from the mask without its highest slot.  `mask_bnd` is the
result: under `CapOk`, every mask table bounds `maskPoly` of the slot polynomials of the group,
as the fold reads them (`IncompleteSlots.groupOf`).

The generator (`certsG`, `stGen`, `mtGen`) recomputes the certificate roots with `gen` and rounds
every mask product up digit by digit; it is used only through `eval%`, and nothing about it is
proved: the stored tables stand on the checks alone.
-/
namespace Uniform2754.IncompleteMaskData

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteSlots IncompleteSolveEval
  IncompleteSolveCert IncompleteSlotMarks IncompleteSlotMarks28 IncompleteSlotRoots IncompleteMaskEval
  IncompleteSlotEval

/-! ### Decoded roots -/

/-- The certificate of a list of classes and a penalty in a list of certificates. -/
def findIn (cs : List (List Weight × Par × Tree)) (cl : List Weight) (pen : ℕ) : Option (Par × Tree) :=
  (cs.find? fun c => c.1 == cl && c.2.1.pen == pen).map (·.2)

theorem findCert_eq (cl : List Weight) (pen : ℕ) : findCert cl pen = findIn certs cl pen := rfl

/-- The decoded root of a slot: parameters and root table, or `none` when `marks` is `none`. -/
def slotPartC (cs : List (List Weight × Par × Tree)) (pen : ℕ) (inner : Bool) (i t p : ℕ) :
    Option (Par × P2) :=
  let sh := shape capTab inner i t 28 p
  if sh.2.1 ≤ 0 then none
  else match findIn cs (classes inner i sh.1 sh.2.2) pen with
    | none => none
    | some c =>
      let x := (lookup c.2 sh.2.1.toNat 28).getD dfl
      if x.N < Dn c.1 28 then some (c.1, (x.U.getD ([], 0)).1) else none

theorem marksData_eq (pen : ℕ) (inner : Bool) (i t p : ℕ) :
    marksData pen inner i t p = (slotPartC certs pen inner i t p).map fun c => rootPoly c.1 28 c.2 := by
  unfold marksData slotPartC
  dsimp only
  rw [← findCert_eq]
  split_ifs
  · rfl
  · cases findCert (classes inner i (shape capTab inner i t 28 p).1 (shape capTab inner i t 28 p).2.2) pen with
    | none => rfl
    | some c =>
      dsimp only
      unfold markVal
      split_ifs <;> rfl

/-- The side conditions of every certificate. -/
noncomputable def certsX : Bool := certs.all fun c => decide (0 < c.2.1.X) && decide (c.2.1.X * 2 ^ D ≤ 2 ^ (W - 9))

theorem certsX_ok : certsX = true := by decide +kernel

theorem partOk_certs (pen : ℕ) (inner : Bool) (i t p : ℕ) : PartOk (slotPartC certs pen inner i t p) := by
  intro pp P h
  unfold slotPartC at h
  dsimp only at h
  split_ifs at h
  cases hf : findIn certs _ pen with
  | none => rw [hf] at h; cases h
  | some c =>
    rw [hf] at h
    dsimp only at h
    split_ifs at h
    cases h
    obtain ⟨hT, hL, _⟩ := findCert_rep _ _ c.1 c.2 (by rw [findCert_eq, hf])
    unfold findIn at hf
    cases hc : certs.find? (fun c => c.1 == _ && c.2.1.pen == pen) with
    | none => rw [hc] at hf; cases hf
    | some c' =>
      rw [hc, Option.map_some, Option.some.injEq] at hf
      have hm := List.mem_of_find?_eq_some hc
      have hx := certsX_ok
      unfold certsX at hx
      rw [List.all_eq_true] at hx
      have := hx c' hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      subst hf
      exact ⟨hL, this.1, this.2⟩

/-! ### The slot bound -/

theorem slotOf_inner (mo mi mi' : Option SPoly) (mode : Bool) (i t : ℕ) (hi : ¬ i < 4) :
    slotOf mo mi mode i t = slotOf mo mi' mode i t := by
  unfold slotOf
  cases mo with
  | none => rfl
  | some rest => simp [hi]

/-- **The slot tables bound the slots** at every root of cuts 28 and 32. -/
theorem slot_bnd (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (pen : ℕ) (hp : pen ∈ [3, 8, 15])
    (b : ℕ) (hb : b ∈ [28, 32]) (i : ℕ) (hi : i ∈ [1, 2, 3, 4]) (p : ℕ) (hp30 : p < 30) (good : Bool) :
    Bnd (slotTab (slotPartC certs pen false i (b + i) p) (slotPartC certs pen true i (b + i) p) good i (b + i) (29 - p))
      (slot capf pen good i (b + i) 28 p) (29 - p) := by
  have hb' : b = 28 ∨ b = 32 := by simpa using hb
  have hi' : 1 ≤ i ∧ i ≤ 4 := by simp at hi; omega
  obtain ⟨h1, h2⟩ := marks_data capf hc pen hp b hb i hi p hp30
  rw [slot_eq_slotOf, h1]
  by_cases h4 : i < 4
  · rw [h2 h4, marksData_eq, marksData_eq]
    exact slotTab_bnd _ _ (partOk_certs _ _ _ _ _) (partOk_certs _ _ _ _ _) good i (b + i) (29 - p) (by omega)
  · rw [slotOf_inner _ _ ((slotPartC certs pen true i (b + i) p).map fun c => rootPoly c.1 28 c.2) _ _ _ h4,
      marksData_eq]
    exact slotTab_bnd _ _ (partOk_certs _ _ _ _ _) (partOk_certs _ _ _ _ _) good i (b + i) (29 - p) (by omega)

/-! ### Checks -/

/-- Decoded table `p` of row `i`. -/
def tabAt (L : List (List P2)) (i p : ℕ) : P2 := decT ((L.getD i []).getD p [])

/-- The digit masks, as literals. -/
def HB : ℕ := hm W Bb 30
def HR : ℕ := hm W (W - 1) 60

/-- Row `i` of the slot tables against the certified roots. -/
noncomputable def stChk (b pen : ℕ) (good : Bool) (ST : List (List P2)) (i : ℕ) : Bool :=
  (List.range 30).all fun p =>
    tabAt ST i p == slotTab (slotPartC certs pen false (i + 1) (b + i + 1) p)
      (slotPartC certs pen true (i + 1) (b + i + 1) p) good (i + 1) (b + i + 1) (29 - p)
    && cellsOk HB (tabAt ST i p)

/-- The highest slot of a mask. -/
def topBit (m : ℕ) : ℕ := if 8 ≤ m then 3 else if 4 ≤ m then 2 else if 2 ≤ m then 1 else 0

theorem slotsOf_top : ∀ m, m < 16 → 0 < m → slotsOf m = topBit m :: slotsOf (m - 2 ^ topBit m) := by
  decide

theorem slotsOf_zero : slotsOf 0 = [] := by decide

/-- The 16 masks at `a` names. -/
def mtChk (ST MT : List (List P2)) (a : ℕ) : Bool :=
  tabAt MT a 0 == oneT && (List.range 15).all fun m' =>
    cellsOk HB (tabAt MT a (m' + 1)) &&
      tabRound HR (29 - a) (twist (tabAt MT a (m' + 1 - 2 ^ topBit (m' + 1)))
        (fun p => tabAt ST (topBit (m' + 1)) p) a) (tabAt MT a (m' + 1)) 0

theorem HB_eq : HB = hm W Bb 30 := rfl
theorem HR_eq : HR = hm W (W - 1) 60 := rfl

theorem oneT_ok : cellsOk (hm W Bb 30) oneT = true := by
  rw [← HB_eq]; decide +kernel

/-- **The mask tables bound the mask products.** -/
theorem mask_bnd (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (pen : ℕ) (hp : pen ∈ [3, 8, 15])
    (b : ℕ) (hb : b ∈ [28, 32]) (good : Bool) (ST MT : List (List P2))
    (hst : ∀ i < 4, stChk b pen good ST i = true) (hmt : ∀ a ≤ 29, mtChk ST MT a = true)
    (a : ℕ) (ha : a ≤ 29) :
    ∀ m < 16, Bnd (tabAt MT a m)
      (maskPoly (fun i p => slot capf pen good (i + 1) (b + i + 1) 28 p) (slotsOf m) a) (29 - a)
      ∧ cellsOk (hm W Bb 30) (tabAt MT a m) = true := by
  have hm := hmt a ha
  unfold mtChk at hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hm
  obtain ⟨h0, hrest⟩ := hm
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm16
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [h0, slotsOf_zero]
      exact ⟨bnd_oneT _, oneT_ok⟩
    · obtain ⟨hok, hr⟩ := hrest (m - 1) (by omega)
      rw [Nat.sub_add_cancel h] at hok hr
      have htop : topBit m < 4 := by unfold topBit; split_ifs <;> omega
      have hlt : m - 2 ^ topBit m < m := by
        have : 0 < 2 ^ topBit m := by positivity
        omega
      obtain ⟨hM, hMok⟩ := ih _ hlt (by omega)
      rw [HB_eq] at hok
      rw [HR_eq] at hr
      rw [slotsOf_top m hm16 h]
      refine ⟨mask_step _ (topBit m) _ a ha _ _ _ hM hMok (fun p hp' => ?_) (fun p hp' => ?_) hok hr, hok⟩
      · have hs := hst (topBit m) htop
        unfold stChk at hs
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
        rw [(hs p (by omega)).1]
        have := slot_bnd capf hc pen hp b hb (topBit m + 1) (by simp; omega) p (by omega) good
        rwa [show b + (topBit m + 1) = b + topBit m + 1 by omega] at this
      · have hs := hst (topBit m) htop
        unfold stChk at hs
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
        rw [← HB_eq]
        exact (hs p (by omega)).2

#print axioms mask_bnd

/-! ### Generator (used only through `eval%`) -/

/-- The level-0 trees of the certificates of one penalty, recomputed. -/
def certsG (pen : ℕ) : List (List Weight × Par × Tree) :=
  combos28.filterMap fun g =>
    if g.2.1 = pen then
      let Lv := lvOf pen g.1 g.2.2
      let X := xOf pen Lv g.1 g.2.2
      some (g.1, ⟨pen, Lv, X⟩, (gen ⟨pen, Lv, X⟩ g.1 g.2.2).getD 0 .leaf)
    else none

/-- The slot tables. -/
def stGen (cs : List (List Weight × Par × Tree)) (b pen : ℕ) (good : Bool) : List (List P2) :=
  (List.range 4).map fun i => (List.range 30).map fun p =>
    slotTab (slotPartC cs pen false (i + 1) (b + i + 1) p) (slotPartC cs pen true (i + 1) (b + i + 1) p)
      good (i + 1) (b + i + 1) (29 - p)

/-- Every digit divided by `2^D`, rounded up. -/
def rdN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, N => if N = 0 then 0 else cdiv (N % 2 ^ W) (2 ^ D) + 2 ^ W * rdN f (N / 2 ^ W)

def roundT (N : ℕ) (E : P2) : P2 := (E.take (N + 1)).map fun row => (row.take 30).map (rdN 60)

/-- The mask tables at `a` names, from the slot tables. -/
def masksAt (ST : List (List P2)) (a : ℕ) : List P2 :=
  (List.range 15).foldl (fun acc m' =>
    let m := m' + 1
    let t := topBit m
    acc ++ [roundT (29 - a) (twist (acc.getD (m - 2 ^ t) []) (fun p => (ST.getD t []).getD p []) a)]) [oneT]

def mtGen (ST : List (List P2)) : List (List P2) := (List.range 30).map (masksAt ST)

/-- Both tables, encoded. -/
def genAll (b pen : ℕ) (good : Bool) : List (List P2) × List (List P2) :=
  let st := stGen (certsG pen) b pen good
  (st.map (·.map encT), (mtGen st).map (·.map encT))

end Uniform2754.IncompleteMaskData
