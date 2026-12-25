import Uniform2752ScreenedJudge

/-! Statement and proofs; built by the lead before landing.

`OrderAgrees l` (Uniform2752ScreenedJudge) says that the signer's decoder `unrankWots l`
and the proved decoder `Uniform2752.CountScreen.unrank (layer l)` return the same word for
every rank below `words.card`. Here it is proved for `l = 0` and `l = 1`, the two layers where
all digits have the same width (54, respectively 43) and the signer's tables
(sum 435/396, half sizes 11/10 and 11/11) are the census rows.

In plain words: both decoders pick the left-half sum by scanning sums upward and subtracting the
block sizes, divide the rest into a left rank and a right rank, and then pick digits in
increasing order. With constant digit width `w`, the block sizes of the proved decoder
(`Rank.ways`, `Rank.digitBlock`, `Rank.splitBlock`) are the signer's `cntW` counts
(`ways_const`, proved here by induction on the number of digits).
The one structural difference is the fuel: `splitFind` runs `V` steps, `Rank.split` seeks through
`V + 1` blocks. They agree below `words.card` (`scan_seek_lt`).

Layers 2 and 3 are not covered: their rows are 434/397 (and a width-42 first digit at layer 3),
while the signer tables are 435/396, so `OrderAgrees 2` and `OrderAgrees 3` are false as stated.

No hypothesis is needed: the row geometry comes from `Uniform2752.CountScreen.geometry`. -/

set_option autoImplicit false

namespace Uniform2752.OrderAgrees

open Alias29.Images.Dp (cntW)
open Alias29.Images.FieldTree.Sr (digFind unrankHalf splitFind unrankWots)

/-- The statement: the signer's decoder and the proved unranking agree at layers 0 and 1. -/
def Statement : Prop :=
  Uniform2752.ScreenedJudge.OrderAgrees 0 ∧ Uniform2752.ScreenedJudge.OrderAgrees 1

/-- The signer's word for rank `r` when all digits have width `w` and the total is `s`: the
left-half sum by `splitFind`, then the two halves of sizes `m'` and `n'` by `unrankHalf`. -/
def listOfSplit (w m' n' s r : ℕ) : List ℕ :=
  let x := splitFind w m' n' s s 0 r
  let R := cntW w n' (s - x.1)
  unrankHalf w m' x.1 (x.2 / R) ++ unrankHalf w n' (s - x.1) (x.2 % R)

/-- The same with the half sizes `(n+1)/2` and `n/2` that `Rank.decode` uses. -/
def listOf (w n s r : ℕ) : List ℕ := listOfSplit w ((n + 1) / 2) (n / 2) s r

/-! ### A generic scan -/

/-- Scan blocks `f s0, f (s0+1), ...` for the block that contains rank `r`. -/
def scan (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, s0, r => (s0, r)
  | n + 1, s0, r => if r < f s0 then (s0, r) else scan f n (s0 + 1) (r - f s0)

theorem scan_succ (f : ℕ → ℕ) (n s0 r : ℕ) :
    scan f (n + 1) s0 r = if r < f s0 then (s0, r) else scan f n (s0 + 1) (r - f s0) := rfl

theorem seek_succ (c : ℕ → ℕ) (k r : ℕ) :
    Uniform2752.Rank.seek c (k + 1) r =
      if r < c 0 then (0, r)
      else ((Uniform2752.Rank.seek (fun i => c (i + 1)) k (r - c 0)).1 + 1,
            (Uniform2752.Rank.seek (fun i => c (i + 1)) k (r - c 0)).2) := rfl

theorem seek_lt (c : ℕ → ℕ) (k r : ℕ) (h : r < c 0) :
    Uniform2752.Rank.seek c (k + 1) r = (0, r) := by
  rw [seek_succ, if_pos h]

theorem seek_ge (c : ℕ → ℕ) (k r : ℕ) (h : ¬ r < c 0) :
    Uniform2752.Rank.seek c (k + 1) r =
      ((Uniform2752.Rank.seek (fun i => c (i + 1)) k (r - c 0)).1 + 1,
       (Uniform2752.Rank.seek (fun i => c (i + 1)) k (r - c 0)).2) := by
  rw [seek_succ, if_neg h]

/-- `scan` is `seek` on the shifted blocks `c i = f (s0 + i)`, with the same fuel. -/
theorem scan_seek (f : ℕ → ℕ) : ∀ (n s0 r : ℕ) (c : ℕ → ℕ), (∀ i, c i = f (s0 + i)) →
    scan f n s0 r = (s0 + (Uniform2752.Rank.seek c n r).1, (Uniform2752.Rank.seek c n r).2) := by
  intro n
  induction n with
  | zero => intro s0 r c _; rfl
  | succ n ih =>
    intro s0 r c hc
    have h0 : c 0 = f s0 := hc 0
    by_cases h : r < f s0
    · have h' : r < c 0 := by rw [h0]; exact h
      rw [scan_succ, if_pos h, seek_lt c n r h'] <;> rfl
    · have hn : ¬ r < c 0 := by rw [h0]; exact h
      have hc' : ∀ i, c (i + 1) = f (s0 + 1 + i) := fun i =>
        (hc (i + 1)).trans (congrArg f (by omega))
      rw [scan_succ, if_neg h, seek_ge c n r hn, h0,
        ih (s0 + 1) (r - f s0) (fun i => c (i + 1)) hc']
      exact Prod.ext (by dsimp only; omega) rfl

/-- The same, with fuel one larger on the `seek` side, when the rank is inside the blocks.
This is the `splitFind` (fuel `V`) against `Rank.split` (fuel `V + 1`) difference. -/
theorem scan_seek_lt (f : ℕ → ℕ) : ∀ (n s0 r : ℕ) (c : ℕ → ℕ), (∀ i, c i = f (s0 + i)) →
    r < ∑ i ∈ Finset.range (n + 1), c i →
    scan f n s0 r =
      (s0 + (Uniform2752.Rank.seek c (n + 1) r).1, (Uniform2752.Rank.seek c (n + 1) r).2) := by
  intro n
  induction n with
  | zero =>
    intro s0 r c hc hr
    have h : r < c 0 := by simpa using hr
    rw [seek_lt c 0 r h] <;> rfl
  | succ n ih =>
    intro s0 r c hc hr
    have h0 : c 0 = f s0 := hc 0
    by_cases h : r < f s0
    · have h' : r < c 0 := by rw [h0]; exact h
      rw [scan_succ, if_pos h, seek_lt c (n + 1) r h'] <;> rfl
    · have hn : ¬ r < c 0 := by rw [h0]; exact h
      have hc' : ∀ i, c (i + 1) = f (s0 + 1 + i) := fun i =>
        (hc (i + 1)).trans (congrArg f (by omega))
      have hr' : r - c 0 < ∑ i ∈ Finset.range (n + 1), c (i + 1) := by
        rw [Finset.sum_range_succ'] at hr
        omega
      have hr'' : r - f s0 < ∑ i ∈ Finset.range (n + 1), c (i + 1) := by
        rw [← h0]; exact hr'
      rw [scan_succ, if_neg h, seek_ge c (n + 1) r hn, h0,
        ih (s0 + 1) (r - f s0) (fun i => c (i + 1)) hc' hr'']
      exact Prod.ext (by dsimp only; omega) rfl

/-! ### The signer's loops are scans -/

theorem digFind_scan (w k s : ℕ) : ∀ (n d r : ℕ),
    digFind w k s n d r = scan (fun t => if t ≤ s then cntW w k (s - t) else 0) n d r := by
  intro n
  induction n with
  | zero => intro d r; rfl
  | succ n ih =>
    intro d r
    show (if r < (if d ≤ s then cntW w k (s - d) else 0) then (d, r)
      else digFind w k s n (d + 1) (r - (if d ≤ s then cntW w k (s - d) else 0))) = _
    rw [ih] <;> rfl

theorem splitFind_scan (w h g V : ℕ) : ∀ (n s0 r : ℕ),
    splitFind w h g V n s0 r = scan (fun t => cntW w h t * cntW w g (V - t)) n s0 r := by
  intro n
  induction n with
  | zero => intro s0 r; rfl
  | succ n ih =>
    intro s0 r
    show (if r < cntW w h s0 * cntW w g (V - s0) then (s0, r)
      else splitFind w h g V n (s0 + 1) (r - cntW w h s0 * cntW w g (V - s0))) = _
    rw [ih] <;> rfl

/-! ### Block sizes of constant-width digit strings are `cntW` -/

theorem ways_const (w : ℕ) : ∀ (k s : ℕ),
    Uniform2752.Rank.ways (fun _ : Fin k => w) s = cntW w k s := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [Uniform2752.Rank.ways_eq, cntW]
    by_cases hs : s = 0
    · rw [if_pos hs, Finset.card_eq_one]
      refine ⟨fun i => i.elim0, ?_⟩
      ext d
      simp only [Finset.mem_singleton, Uniform2752.Rank.mem_words]
      constructor
      · intro _
        funext i
        exact i.elim0
      · intro _
        refine ⟨fun i => i.elim0, ?_⟩
        simp [hs]
    · rw [if_neg hs, Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have h := (Uniform2752.Rank.mem_words.mp hd).2
      rw [Fin.sum_univ_zero] at h
      exact hs h.symm
  | succ k ih =>
    intro s
    rw [Uniform2752.Rank.ways_eq, Uniform2752.Rank.by_digit, cntW]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold Uniform2752.Rank.digitBlock
    split_ifs
    · exact ih (s - d)
    · rfl

/-! ### One half: `unrankHalf` against `Rank.half` -/

theorem digFind_eq_seek (w k s r : ℕ) :
    digFind w k s w 0 r =
      Uniform2752.Rank.seek (Uniform2752.Rank.digitBlock (fun _ : Fin (k + 1) => w) s) w r := by
  rw [digFind_scan]
  have hc : ∀ i, Uniform2752.Rank.digitBlock (fun _ : Fin (k + 1) => w) s i =
      (fun t => if t ≤ s then cntW w k (s - t) else 0) (0 + i) := by
    intro i
    unfold Uniform2752.Rank.digitBlock
    simp only [Nat.zero_add]
    split_ifs
    · exact ways_const w k (s - i)
    · rfl
  rw [scan_seek _ w 0 r _ hc]
  exact Prod.ext (Nat.zero_add _) rfl

theorem half_succ {n : ℕ} (v : Uniform2753.CountScreen.Digits (n + 1)) (s r : ℕ) :
    Uniform2752.Rank.half v s r =
      (Fin.cons (α := fun _ => ℕ)
        (Uniform2752.Rank.seek (Uniform2752.Rank.digitBlock v s) (v 0) r).1
        (Uniform2752.Rank.half (Fin.tail v)
          (s - (Uniform2752.Rank.seek (Uniform2752.Rank.digitBlock v s) (v 0) r).1)
          (Uniform2752.Rank.seek (Uniform2752.Rank.digitBlock v s) (v 0) r).2) :
        Uniform2753.CountScreen.Digits (n + 1)) := rfl

theorem unrankHalf_succ (w k s r : ℕ) :
    unrankHalf w (k + 1) s r =
      (digFind w k s w 0 r).1 ::
        unrankHalf w k (s - (digFind w k s w 0 r).1) (digFind w k s w 0 r).2 := rfl

theorem half_const (w : ℕ) : ∀ (k s r : ℕ),
    List.ofFn (Uniform2752.Rank.half (fun _ : Fin k => w) s r) = unrankHalf w k s r := by
  intro k
  induction k with
  | zero => intro s r; simp [unrankHalf]
  | succ k ih =>
    intro s r
    have hp := digFind_eq_seek w k s r
    rw [half_succ, ← hp, List.ofFn_succ, unrankHalf_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact ih _ _

/-! ### Both halves: `listOfSplit` against `Rank.split` -/

theorem split_def {m n : ℕ} (v : Uniform2753.CountScreen.Digits (m + n)) (s r : ℕ) :
    Uniform2752.Rank.split v s r =
      Fin.append
        (Uniform2752.Rank.half (Uniform2752.Rank.left v)
          (Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).1
          ((Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).2 /
            Uniform2752.Rank.ways (Uniform2752.Rank.right v)
              (s - (Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).1)))
        (Uniform2752.Rank.half (Uniform2752.Rank.right v)
          (s - (Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).1)
          ((Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).2 %
            Uniform2752.Rank.ways (Uniform2752.Rank.right v)
              (s - (Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock v s) (s + 1) r).1))) := rfl

theorem split_const (w m' n' s r : ℕ)
    (hr : r < (Uniform2752.Rank.words (fun _ : Fin (m' + n') => w) s).card) :
    List.ofFn (Uniform2752.Rank.split (fun _ : Fin (m' + n') => w) s r) =
      listOfSplit w m' n' s r := by
  have hsb : ∀ t, Uniform2752.Rank.splitBlock (fun _ : Fin (m' + n') => w) s t =
      cntW w m' t * cntW w n' (s - t) := by
    intro t
    show Uniform2752.Rank.ways (fun _ : Fin m' => w) t *
      Uniform2752.Rank.ways (fun _ : Fin n' => w) (s - t) = _
    rw [ways_const, ways_const]
  rw [Uniform2752.Rank.by_sum] at hr
  have hp : splitFind w m' n' s s 0 r =
      Uniform2752.Rank.seek (Uniform2752.Rank.splitBlock (fun _ : Fin (m' + n') => w) s)
        (s + 1) r := by
    rw [splitFind_scan]
    have hc : ∀ i, Uniform2752.Rank.splitBlock (fun _ : Fin (m' + n') => w) s i =
        (fun t => cntW w m' t * cntW w n' (s - t)) (0 + i) := by
      intro i
      rw [hsb, Nat.zero_add]
    rw [scan_seek_lt _ s 0 r _ hc hr]
    exact Prod.ext (Nat.zero_add _) rfl
  have hR : Uniform2752.Rank.ways (Uniform2752.Rank.right (fun _ : Fin (m' + n') => w))
      (s - (splitFind w m' n' s s 0 r).1) = cntW w n' (s - (splitFind w m' n' s s 0 r).1) :=
    ways_const w n' _
  rw [split_def, List.ofFn_fin_append, ← hp, hR]
  exact congrArg₂ (· ++ ·) (half_const w m' _ _) (half_const w n' _ _)

theorem decoderAt_const {m' n' k : ℕ} (h : m' + n' = k) (w s r : ℕ)
    (hr : r < (Uniform2752.Rank.words (fun _ : Fin k => w) s).card) :
    List.ofFn (Uniform2752.Rank.decoderAt h (fun _ : Fin k => w) s r) =
      listOfSplit w m' n' s r := by
  subst h
  exact split_const w m' n' s r hr

/-- The proved decoder on constant widths is the signer's word. -/
theorem decode_const (w n s r : ℕ)
    (hr : r < (Uniform2752.Rank.words (fun _ : Fin n => w) s).card) :
    List.ofFn (Uniform2752.Rank.decode (fun _ : Fin n => w) s r) = listOf w n s r :=
  decoderAt_const (m' := (n + 1) / 2) (n' := n / 2) (by omega) w s r hr

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-! ### The theorem -/

/-- `OrderAgrees l` for a layer with constant digit width `w`, once the signer's word is
read as `listOf`. -/
theorem orderAgrees_of {l w : ℕ}
    (hw : ∀ i, (Uniform2752.CountScreen.layer l).widths i = w)
    (hU : ∀ r, unrankWots l r =
      listOf w ((Uniform2752.CountScreen.layer l).plain + 9) (Uniform2752.CountScreen.newV l) r) :
    Uniform2752.ScreenedJudge.OrderAgrees l := by
  intro r hr
  have hc : (Uniform2752.CountScreen.layer l).widths =
      fun _ : Fin ((Uniform2752.CountScreen.layer l).plain + 9) => w := funext hw
  have hr0 : r < (Uniform2752.Rank.words (Uniform2752.CountScreen.layer l).widths
      (Uniform2752.CountScreen.newV l)).card := hr
  rw [hc] at hr0
  have hdec : Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r =
      Uniform2752.Rank.decode
        (fun _ : Fin ((Uniform2752.CountScreen.layer l).plain + 9) => w)
        (Uniform2752.CountScreen.newV l) r := by
    show Uniform2752.Rank.decode (Uniform2752.CountScreen.layer l).widths
      (Uniform2752.CountScreen.newV l) r = _
    rw [hc]
  have hE := decode_const w ((Uniform2752.CountScreen.layer l).plain + 9)
    (Uniform2752.CountScreen.newV l) r hr0
  funext i
  show (unrankWots l r).getD i.val 0 = Uniform2752.CountScreen.unrank
    (Uniform2752.CountScreen.layer l) r i
  rw [hU r, hdec, ← hE, getD_ofFn]

theorem widths_zero : ∀ i, (Uniform2752.CountScreen.layer 0).widths i = 54 := fun i => by
  have h := Uniform2752.CountScreen.geometry.2.2 0 (by decide) i
  simpa using h

theorem widths_one : ∀ i, (Uniform2752.CountScreen.layer 1).widths i = 43 := fun i => by
  have h := Uniform2752.CountScreen.geometry.2.2 1 (by decide) i
  simpa using h

/-- Layer 0: sum 435, 21 positions of width 54, halves 11 and 10. -/
theorem orderAgrees_zero : Uniform2752.ScreenedJudge.OrderAgrees 0 :=
  orderAgrees_of (w := 54) widths_zero (fun _ => rfl)

/-- Layer 1: sum 396, 22 positions of width 43, halves 11 and 11. -/
theorem orderAgrees_one : Uniform2752.ScreenedJudge.OrderAgrees 1 :=
  orderAgrees_of (w := 43) widths_one (fun _ => rfl)

theorem statement_holds : Statement := ⟨orderAgrees_zero, orderAgrees_one⟩

#print axioms scan_seek
#print axioms scan_seek_lt
#print axioms ways_const
#print axioms half_const
#print axioms split_const
#print axioms decode_const
#print axioms orderAgrees_of
#print axioms orderAgrees_zero
#print axioms orderAgrees_one
#print axioms statement_holds
end Uniform2752.OrderAgrees
