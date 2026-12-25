import Uniform2752OrderAgrees
import Uniform2752StartCounts
import Uniform2752SignerTables

/-! Statement and proofs; built by the lead before landing.

The layer 3 decoder `unrankWots3` (Uniform2752StartCounts) against the proved decoder
`Uniform2752.Rank.decode` on the layer 3 row (22 digits, first width 42, others 43, sum 397).

* `total3_eq`: `total3 = nHtx 3`. The census chain is `Uniform2752.CountScreen.checked 3`
  (decided in the kernel) -> `Uniform2752.CountScreen.counts` (`words.card = newNX 3`) ->
  `Uniform2752.SignerTables.nHtx_card`. `total3` is the `Rank.by_sum` split of that card:
  `card_eq` below, using `ways_firstW` (left half = `cntFirst 42 43 11`) and
  `Uniform2752.OrderAgrees.ways_const` (right half = `cntW 43 11`). The additive form
  `Uniform2752.StartCounts.cntFirst_add` gives the left count as `cntW 43 11 - cntW 43 10`
  shifted by 42 (`total3_eq_sub`).
* `unrank3Spec`: `Unrank3Spec`, no hypothesis. The method is that of
  `Uniform2752.OrderAgrees`: the signer loops are scans (`Bud.find` = `scan`), a scan is a `seek`
  (`scan_seek_lt`), and `Rank.half` on the left half peels the first digit (width 42) by `seek` and
  continues on a constant-width tail (`half_firstW`). So `unrankWots3 r` is the list of
  `Rank.decode`, which lies in `Rank.words` by `Rank.decode_spec`. -/

set_option autoImplicit false

namespace Uniform2752.Unrank3

open Alias29.Images.Dp (cntW)
open Alias29.Images.FieldTree.Sr (digFind unrankHalf)
open Uniform2753.CountScreen (Digits)
open Uniform2752.StartCounts (cntFirst unrankFirst unrankWots3 Word3 total3 Unrank3Spec)

/-! ### Widths: the first digit `w0`, the others `w` -/

/-- Widths `w0, w, w, ...`. -/
def firstW (w0 w k : ℕ) : Digits k := fun i => if i.val = 0 then w0 else w

theorem tail_firstW (w0 w k : ℕ) :
    Fin.tail (firstW w0 w (k + 1)) = fun _ : Fin k => w := by
  funext i
  simp [Fin.tail, firstW]

theorem firstW_zero (w0 w k : ℕ) : firstW w0 w (k + 1) 0 = w0 := by
  simp [firstW]

/-- The count of the left half is the census count of the box `firstW`. -/
theorem ways_firstW (w0 w k s : ℕ) :
    Uniform2752.Rank.ways (firstW w0 w (k + 1)) s = cntFirst w0 w (k + 1) s := by
  rw [Uniform2752.Rank.ways_eq, Uniform2752.Rank.by_digit]
  unfold cntFirst
  rw [Nat.add_sub_cancel, firstW_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold Uniform2752.Rank.digitBlock
  rw [tail_firstW]
  split_ifs
  · exact Uniform2752.OrderAgrees.ways_const w k (s - d)
  · rfl

/-- `Bud.find` is the generic scan of `OrderAgrees`. -/
theorem find_eq_scan (c : ℕ → ℕ) : ∀ (n d r : ℕ),
    Alias29.Images.FieldTree.Sr.Bud.find c n d r = Uniform2752.OrderAgrees.scan c n d r
  | 0, _, _ => rfl
  | n + 1, d, r => by
    show (if r < c d then (d, r)
        else Alias29.Images.FieldTree.Sr.Bud.find c n (d + 1) (r - c d)) =
      (if r < c d then (d, r) else Uniform2752.OrderAgrees.scan c n (d + 1) (r - c d))
    rw [find_eq_scan c n (d + 1) (r - c d)]

/-! ### The first digit by `seek` -/

theorem digFind_eq_seek_first (w0 w k s r : ℕ) :
    digFind w k s w0 0 r =
      Uniform2752.Rank.seek
        (Uniform2752.Rank.digitBlock (firstW w0 w (k + 1)) s) w0 r := by
  rw [Uniform2752.OrderAgrees.digFind_scan]
  have hc : ∀ i, Uniform2752.Rank.digitBlock (firstW w0 w (k + 1)) s i =
      (fun t => if t ≤ s then cntW w k (s - t) else 0) (0 + i) := by
    intro i
    unfold Uniform2752.Rank.digitBlock
    rw [tail_firstW]
    simp only [Nat.zero_add]
    split_ifs
    · exact Uniform2752.OrderAgrees.ways_const w k (s - i)
    · rfl
  rw [Uniform2752.OrderAgrees.scan_seek _ w0 0 r _ hc]
  exact Prod.ext (Nat.zero_add _) rfl

/-- The left half: first digit by `seek`, the constant tail by `half_const`. -/
theorem half_firstW (w0 w k s r : ℕ) :
    List.ofFn (Uniform2752.Rank.half (firstW w0 w (k + 1)) s r) =
      unrankFirst w0 w (k + 1) s r := by
  have hp := digFind_eq_seek_first w0 w k s r
  unfold unrankFirst
  simp only [Nat.add_sub_cancel]
  rw [Uniform2752.OrderAgrees.half_succ, firstW_zero, ← hp, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, tail_firstW]
  rw [Uniform2752.OrderAgrees.half_const]

/-! ### Both halves -/

theorem left_firstW (w0 w k n : ℕ) :
    Uniform2752.Rank.left (firstW w0 w (k + 1 + n)) = firstW w0 w (k + 1) := by
  funext i
  simp [Uniform2752.Rank.left, firstW]

theorem right_firstW (w0 w k n : ℕ) :
    Uniform2752.Rank.right (firstW w0 w (k + 1 + n)) = fun _ : Fin n => w := by
  funext i
  simp only [Uniform2752.Rank.right, firstW, Fin.coe_natAdd]
  rw [if_neg (by omega)]

theorem splitBlock_firstW (w0 w k n s t : ℕ) :
    Uniform2752.Rank.splitBlock (firstW w0 w (k + 1 + n)) s t =
      cntFirst w0 w (k + 1) t * cntW w n (s - t) := by
  unfold Uniform2752.Rank.splitBlock
  rw [left_firstW, right_firstW, ways_firstW, Uniform2752.OrderAgrees.ways_const]

/-- The number of words, split by the left sum. -/
theorem card_firstW (w0 w k n s : ℕ) :
    (Uniform2752.Rank.words (firstW w0 w (k + 1 + n)) s).card =
      ∑ t ∈ Finset.range (s + 1), cntFirst w0 w (k + 1) t * cntW w n (s - t) := by
  rw [Uniform2752.Rank.by_sum]
  exact Finset.sum_congr rfl fun t _ => splitBlock_firstW w0 w k n s t

/-- The decoder of the two halves, with the left half starting on a first digit. -/
def unrankSplit (w0 w k n s r : ℕ) : List ℕ :=
  let x := Alias29.Images.FieldTree.Sr.Bud.find
    (fun d => cntFirst w0 w (k + 1) d * cntW w n (s - d)) s 0 r
  let R := cntW w n (s - x.1)
  unrankFirst w0 w (k + 1) x.1 (x.2 / R) ++ unrankHalf w n (s - x.1) (x.2 % R)

theorem split_firstW (w0 w k n s r : ℕ)
    (hr : r < (Uniform2752.Rank.words (firstW w0 w (k + 1 + n)) s).card) :
    List.ofFn (Uniform2752.Rank.split (firstW w0 w (k + 1 + n)) s r) =
      unrankSplit w0 w k n s r := by
  have hL := left_firstW w0 w k n
  have hR := right_firstW w0 w k n
  have hR2 : ∀ t, Uniform2752.Rank.ways (Uniform2752.Rank.right (firstW w0 w (k + 1 + n))) t =
      cntW w n t := fun t => by
    rw [hR]
    exact Uniform2752.OrderAgrees.ways_const w n t
  rw [Uniform2752.Rank.by_sum] at hr
  have hp : Alias29.Images.FieldTree.Sr.Bud.find
      (fun d => cntFirst w0 w (k + 1) d * cntW w n (s - d)) s 0 r =
      Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock (firstW w0 w (k + 1 + n)) s)
        (s + 1) r := by
    rw [find_eq_scan]
    have hc : ∀ i, Uniform2752.Rank.splitBlock (firstW w0 w (k + 1 + n)) s i =
        (fun t => cntFirst w0 w (k + 1) t * cntW w n (s - t)) (0 + i) := by
      intro i
      rw [splitBlock_firstW, Nat.zero_add]
    rw [Uniform2752.OrderAgrees.scan_seek_lt _ s 0 r _ hc hr]
    exact Prod.ext (Nat.zero_add _) rfl
  rw [Uniform2752.OrderAgrees.split_def, List.ofFn_fin_append, ← hp, hR2, hL, hR]
  unfold unrankSplit
  exact congrArg₂ (· ++ ·) (half_firstW w0 w k _ _) (Uniform2752.OrderAgrees.half_const w n _ _)

theorem decoderAt_firstW {m' n' k : ℕ} (h : m' + n' = k) (k0 : ℕ) (hm : m' = k0 + 1)
    (n0 : ℕ) (hn : n' = n0) {w0 w : ℕ} (W : Digits k)
    (hW : ∀ i : Fin k, W i = if i.val = 0 then w0 else w) (s r : ℕ)
    (hr : r < (Uniform2752.Rank.words W s).card) :
    List.ofFn (Uniform2752.Rank.decoderAt h W s r) = unrankSplit w0 w k0 n0 s r := by
  subst hm
  subst hn
  subst h
  have hW' : W = firstW w0 w (k0 + 1 + _) := funext hW
  subst hW'
  exact split_firstW w0 w k0 _ s r hr

/-! ### Layer 3 -/

theorem plain3 : (Uniform2752.CountScreen.layer 3).plain + 9 = 22 := by
  have h := Uniform2752.CountScreen.geometry.2.1 3 (by decide)
  omega

theorem widths3 (i : Fin ((Uniform2752.CountScreen.layer 3).plain + 9)) :
    (Uniform2752.CountScreen.layer 3).widths i = if i.val = 0 then 42 else 43 := by
  have h := Uniform2752.CountScreen.geometry.2.2 3 (by decide) i
  simpa using h

/-- The proved decoder on layer 3 is the signer's decoder `unrankWots3`. -/
theorem decode3_eq (r : ℕ)
    (hr : r < (Uniform2752.Rank.words (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3)).card) :
    List.ofFn (Uniform2752.Rank.decode (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3) r) = unrankWots3 r := by
  have hk := plain3
  have h := decoderAt_firstW
    (m' := ((Uniform2752.CountScreen.layer 3).plain + 9 + 1) / 2)
    (n' := ((Uniform2752.CountScreen.layer 3).plain + 9) / 2)
    (k := (Uniform2752.CountScreen.layer 3).plain + 9) (by omega) 10 (by omega) 11 (by omega)
    (w0 := 42) (w := 43) (Uniform2752.CountScreen.layer 3).widths widths3
    (Uniform2752.CountScreen.newV 3) r hr
  exact h

/-- The words of layer 3 from a digit vector of length 22. -/
theorem word3_of {k : ℕ} (hk : k = 22) (d : Digits k)
    (hd : ∀ i : Fin k, d i < if i.val = 0 then 42 else 43) (hs : ∑ i, d i = 397) :
    Word3 (List.ofFn d) := by
  subst hk
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro h
    rw [List.getElem_ofFn]
    simpa using hd ⟨0, by norm_num⟩
  · intro x hx
    rw [List.ofFn_succ, List.tail_cons, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simpa using hd i.succ
  · rw [List.sum_ofFn]
    exact hs

/-- The card of the layer 3 word set is `total3`. -/
theorem card_eq :
    (Uniform2752.Rank.words (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3)).card = total3 := by
  have key : ∀ (k : ℕ), k = 11 + 11 → ∀ w : Digits k,
      (∀ i : Fin k, w i = if i.val = 0 then 42 else 43) →
      (Uniform2752.Rank.words w 397).card = total3 := by
    intro k hk w hw
    subst hk
    have hw' : w = firstW 42 43 (10 + 1 + 11) := funext hw
    subst hw'
    exact card_firstW 42 43 10 11 397
  have hk := plain3
  exact key _ (by omega) _ widths3

/-- `total3 = nHtx 3`: the card of the census row, `Uniform2752.CountScreen.counts`. -/
theorem total3_eq : total3 = Uniform2752.SignerTables.nHtx 3 := by
  have h : (Uniform2752.Rank.words (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3)).card = Uniform2752.SignerTables.nHtx 3 :=
    Uniform2752.SignerTables.nHtx_card (l := 3) (by decide)
  exact card_eq.symm.trans h

/-- The left count by subtraction (`cntFirst_43_11_eq`). -/
theorem total3_eq_sub : total3 =
    ∑ j ∈ Finset.range 398,
      (cntW 43 11 j - (if 42 ≤ j then cntW 43 10 (j - 42) else 0)) * cntW 43 11 (397 - j) := by
  unfold total3
  exact Finset.sum_congr rfl fun j _ => by
    rw [Uniform2752.StartCounts.cntFirst_43_11_eq]

theorem newV3 : Uniform2752.CountScreen.newV 3 = 397 := rfl

/-- Everything on an abstract width vector: a decoded word of 22 digits with the layer 3 widths
and sum 397 is a `Word3`. No concrete layer occurs in the statement or the proof. -/
theorem word3_of_decode {k : ℕ} (hk : k = 22) (w : Digits k)
    (hw : ∀ i : Fin k, w i = if i.val = 0 then 42 else 43) (s r : ℕ) (hs : s = 397)
    (hr : r < (Uniform2752.Rank.words w s).card) :
    Word3 (List.ofFn (Uniform2752.Rank.decode w s r)) := by
  have h := Uniform2752.Rank.decode_spec w s r hr
  have hm := Uniform2752.Rank.mem_words.mp h.1
  refine word3_of hk _ (fun i => ?_) (hm.2.trans hs)
  have hi := hm.1 i
  rw [hw i] at hi
  exact hi

theorem unrank3Spec : Unrank3Spec := by
  unfold Unrank3Spec
  intro r hr
  have hr' : r < (Uniform2752.Rank.words (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3)).card := by
    rw [card_eq]
    exact hr
  rw [← decode3_eq r hr']
  exact word3_of_decode (k := (Uniform2752.CountScreen.layer 3).plain + 9) plain3
    (Uniform2752.CountScreen.layer 3).widths widths3 (Uniform2752.CountScreen.newV 3) r newV3 hr'

#print axioms word3_of_decode
#print axioms ways_firstW
#print axioms find_eq_scan
#print axioms half_firstW
#print axioms split_firstW
#print axioms decoderAt_firstW
#print axioms decode3_eq
#print axioms word3_of
#print axioms card_eq
#print axioms total3_eq
#print axioms total3_eq_sub
#print axioms unrank3Spec

end Uniform2752.Unrank3
