import Alias29JointWord
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Counts
/-! ### Number of WOTS words -/

/-- Continue with the literal value of `n` (kernel evaluation). -/
def litK {β : Type} (n : Nat) (k : Nat → β) : β := match Nat.add n 1 with | 0 => k 0 | m + 1 => k m

theorem litK_eq {β : Type} (n : Nat) (k : Nat → β) : litK n k = k n := rfl

/-- Sliding window sums of the first list; the second list holds the entries that leave the window, `c` is the last sum. -/
def slide : Nat → List Nat → List Nat → List Nat
  | c, a :: as, b :: bs => litK (Nat.sub (Nat.add c a) b) fun c' => c' :: slide c' as bs
  | _, _, _ => []

/-- `cntW w k 0, ..., cntW w k V`. -/
def cntRow (w V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => slide 0 (cntRow w V k) (List.replicate w 0 ++ cntRow w V k)

/-- Window sum of `f` at `t`. -/
def win (w : Nat) (f : Nat → Nat) (t : Nat) : Nat := ∑ d ∈ Finset.range w, if d ≤ t then f (t - d) else 0

theorem win_succ (w : Nat) (f : Nat → Nat) (t : Nat) :
    win w f (t + 1) + (if w ≤ t + 1 then f (t + 1 - w) else 0) = win w f t + f (t + 1) := by
  have e := (Finset.sum_range_succ (fun d => if d ≤ t + 1 then f (t + 1 - d) else 0) w).symm.trans
    (Finset.sum_range_succ' (fun d => if d ≤ t + 1 then f (t + 1 - d) else 0) w)
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.zero_le, if_true, Nat.sub_zero] at e
  exact e

theorem win_zero {w : Nat} (hw : 0 < w) (f : Nat → Nat) : win w f 0 = f 0 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [win, Finset.sum_range_succ', Finset.sum_eq_zero fun d _ => if_neg (by omega)]
  simp

theorem slide_map (w : Nat) (f : Nat → Nat) : ∀ n s (bs : List Nat), n ≤ bs.length →
    (∀ i < n, bs.getD i 0 = if w ≤ s + 1 + i then f (s + 1 + i - w) else 0) →
    slide (win w f s) ((List.range' (s + 1) n).map f) bs = (List.range' (s + 1) n).map (win w f)
  | 0, _, _, _, _ => by rw [List.range'_zero, List.map_nil, slide]; rfl; simp
  | n + 1, s, [], h, _ => by simp at h
  | n + 1, s, b :: bs, h, hb => by
    have h0 := hb 0 (by omega)
    rw [List.getD_cons_zero, Nat.add_zero] at h0
    have e : Nat.sub (Nat.add (win w f s) (f (s + 1))) b = win w f (s + 1) := by
      have := win_succ w f s
      rw [← h0] at this
      change win w f s + f (s + 1) - b = _
      omega
    rw [List.range'_succ, List.map_cons, slide, litK_eq, e, List.map_cons]
    congr 1
    refine slide_map w f n (s + 1) bs (by simpa using h) fun i hi => ?_
    have := hb (i + 1) (by omega)
    rw [List.getD_cons_succ] at this
    rw [this, show s + 1 + (i + 1) = s + 1 + 1 + i by omega]

theorem slide_row {w : Nat} (hw : 0 < w) (V : Nat) (f : Nat → Nat) :
    slide 0 ((List.range' 0 (V + 1)).map f) (List.replicate w 0 ++ (List.range' 0 (V + 1)).map f) = (List.range' 0 (V + 1)).map (win w f) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [List.replicate_succ, List.cons_append]
  nth_rw 1 [List.range'_succ]
  nth_rw 2 [List.range'_succ]
  rw [List.map_cons, slide, litK_eq, List.map_cons]
  have e : Nat.sub (Nat.add 0 (f 0)) 0 = win (v + 1) f 0 := by rw [win_zero hw]; exact Nat.zero_add _
  rw [e]
  congr 1
  refine slide_map (v + 1) f V 0 _ (by simp; omega) fun i hi => ?_
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < v
  · rw [List.getElem?_append_left (by simpa using h), if_neg (by omega)]; simp [h]
  · rw [List.getElem?_append_right (by simpa using h), if_pos (by omega), List.getElem?_map, List.length_replicate,
      List.getElem?_range' (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega

theorem cntRow_eq {w : Nat} (hw : 0 < w) (V : Nat) : ∀ k, cntRow w V k = (List.range' 0 (V + 1)).map (cntW w k)
  | 0 => by
    rw [cntRow, List.range'_succ, List.map_cons]
    congr 1
    symm
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_range'_1.1 ht).1
    rw [cntW, if_neg (by omega)]
  | k + 1 => by
    rw [cntRow, cntRow_eq hw V k]
    exact slide_row hw V (cntW w k)

/-- Number of words, from one row. -/
def totRow (w V h g : Nat) : Nat := (List.zipWith (· * ·) (cntRow w V h) (cntRow w V g).reverse).sum

theorem totRow_eq {w : Nat} (hw : 0 < w) (V h g : Nat) : totRow w V h g = ∑ j ∈ Finset.range (V + 1), cntW w h j * cntW w g (V - j) := by
  have e : (cntRow w V g).reverse = (List.range' 0 (V + 1)).map fun j => cntW w g (V - j) := by
    rw [cntRow_eq hw]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp at h1 ⊢
  rw [totRow, e, cntRow_eq hw, List.zipWith_map, List.zipWith_self, ← List.range_eq_range']
  rfl

theorem totRow_all : ∀ l < 4, N_HTX l = totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel

/-! ### Digit sum of an unranked word -/

theorem digFind_spec (w k s : Nat) : ∀ fuel d r, r < (∑ j ∈ Finset.range fuel, if d + j ≤ s then cntW w k (s - (d + j)) else 0) →
    (digFind w k s fuel d r).1 ≤ s ∧ (digFind w k s fuel d r).2 < cntW w k (s - (digFind w k s fuel d r).1)
  | 0, _, _, h => by simp at h
  | fuel + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
    simp only [digFind]
    by_cases hr : r < if d ≤ s then cntW w k (s - d) else 0
    · rw [if_pos hr]
      by_cases hd : d ≤ s
      · rw [if_pos hd] at hr; exact ⟨hd, hr⟩
      · rw [if_neg hd] at hr; omega
    · rw [if_neg hr]
      exact digFind_spec w k s fuel (d + 1) _ (by omega)

theorem unrankHalf_spec (w : Nat) : ∀ k s r, r < cntW w k s → (unrankHalf w k s r).length = k ∧ (unrankHalf w k s r).sum = s
  | 0, s, r, h => by
    rw [cntW] at h
    by_cases hs : s = 0
    · simp [unrankHalf, hs]
    · rw [if_neg hs] at h; omega
  | k + 1, s, r, h => by
    have := digFind_spec w k s w 0 r (by simpa only [cntW, Nat.zero_add] using h)
    have ih := unrankHalf_spec w k _ _ this.2
    simp only [unrankHalf]
    rw [List.length_cons, List.sum_cons, ih.1, ih.2]
    omega

end Counts

end Alias29.Images.FieldTree.Sr

