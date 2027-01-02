import Uniform2752RetainedFrontGaps
import Uniform2752InteriorBandSieveUpperRef

/-!
The main part of `sieve(q, r)` for evaluation: `partialW w q r caps i` walks the
literal `bins(i)` rows of `binsD i` key by key, keeps the running maximum of the
levels incrementally (the `while` loop of the Python `sieve`), and packs the
products over `h` and `col` in fields of `w` bits, field `21 j + col` for the
`j`-th level and column `col`.

`partialW_eq`: it is the packing of the reference `partialRef` at every `w`.
`partial_field`: if the same walk at `w = 0` (the sum of all fields) is below
`2 ^ w`, field `21 j + col` of `partialW w` is `partialRef q r caps i j col`.
-/

namespace Uniform2752RetainedFrontWalk
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsLookup Uniform2752RetainedFrontGaps

/-! ## Packing -/

theorem packR_append (w : Nat) : ∀ (a b : Nat) (f : Nat → Nat),
    packR w f (a + b) = packR w f a + 2 ^ (w * a) * packR w (fun t => f (a + t)) b
  | 0, b, f => by simp [packR]
  | a + 1, b, f => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [packR]
    rw [packR_append w a b (fun s => f (s + 1))]
    have e : (fun t => f (a + t + 1)) = (fun t => f (a + 1 + t)) := by
      funext t; congr 1; omega
    rw [e, Nat.mul_add, Nat.mul_succ, Nat.pow_add, Nat.add_assoc, Nat.mul_assoc]
    congr 2
    exact Nat.mul_left_comm _ _ _

theorem packR_tail (w : Nat) (f : Nat → Nat) (n N : Nat) (hn : n ≤ N)
    (hf : ∀ t, n ≤ t → t < N → f t = 0) : packR w f N = packR w f n := by
  have e := packR_append w n (N - n) f
  rw [show n + (N - n) = N by omega] at e
  rw [e, packR_congr w (N - n) _ (fun _ => 0) (fun t ht => hf (n + t) (by omega) (by omega)),
    packR_zero, Nat.mul_zero, Nat.add_zero]

theorem packR_sum {α : Type} (w n : Nat) (F : α → Nat → Nat) : ∀ L : List α,
    (L.map fun x => packR w (F x) n).sum = packR w (fun t => (L.map fun x => F x t).sum) n
  | [] => by simp only [List.map_nil, List.sum_nil]; exact (packR_zero w n).symm
  | x :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [packR_sum w n F L, ← packR_add]

theorem packR_ite (w n : Nat) (c : Prop) [Decidable c] (F : Nat → Nat) :
    (if c then 0 else packR w F n) = packR w (fun t => if c then 0 else F t) n := by
  by_cases h : c
  · simp only [if_pos h]; exact (packR_zero w n).symm
  · simp only [if_neg h]

/-- Width `0`: the sum of the fields. -/
theorem le_packR_zero : ∀ (n : Nat) (f : Nat → Nat) (t : Nat), t < n → f t ≤ packR 0 f n
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, f, t, ht => by
    simp only [packR, Nat.pow_zero, Nat.one_mul]
    cases t with
    | zero => omega
    | succ t =>
      have := le_packR_zero n (fun s => f (s + 1)) t (by omega)
      omega

/-- Levels, `21 w` bits apart. -/
def packA (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: b => a + 2 ^ (21 * w) * packA w b

theorem div21 (t : Nat) : (21 + t) / 21 = t / 21 + 1 := by omega
theorem mod21 (t : Nat) : (21 + t) % 21 = t % 21 := by omega

theorem packA_mul (w : Nat) (g : Nat → Nat) : ∀ b : List Nat,
    packA w b * packR w g 21 = packR w (fun t => b.getD (t / 21) 0 * g (t % 21)) (21 * b.length)
  | [] => by simp [packA, packR]
  | a :: b => by
    simp only [packA, List.length_cons]
    rw [show 21 * (b.length + 1) = 21 + 21 * b.length by omega, packR_append, Nat.add_mul,
      Nat.mul_assoc, packA_mul w g b, ← packR_mul]
    have e1 : packR w (fun t => (a :: b).getD (t / 21) 0 * g (t % 21)) 21 = packR w (fun t => a * g t) 21 :=
      packR_congr w 21 _ _ fun t ht => by
        rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]; rfl
    have e2 : (fun t => (a :: b).getD ((21 + t) / 21) 0 * g ((21 + t) % 21)) =
        (fun t => b.getD (t / 21) 0 * g (t % 21)) := by
      funext t; rw [div21, mod21]; rfl
    rw [e1, e2, Nat.mul_comm 21 w]

theorem look_none (i : Nat) : ∀ T : List (Nat × Nat), i ∉ T.map (·.1) → look i T = 0
  | [] => fun _ => rfl
  | (j, c) :: T => fun h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hji : ¬ j = i := fun e => h.1 e.symm
    simp only [look, if_neg hji]
    exact look_none i T h.2

/-- Distinct columns below `21`. -/
def SerOK (s : List (Nat × Nat)) : Prop := (s.map (·.1)).Nodup ∧ ∀ z ∈ s, z.1 < 21

theorem encW_ser (w : Nat) : ∀ s : List (Nat × Nat), SerOK s → encW w s = packR w (fun c => look c s) 21
  | [] => fun _ => by simp only [encW, look]; exact (packR_zero w 21).symm
  | (i, c) :: T => fun ⟨hn, hl⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hi : i < 21 := hl (i, c) (List.mem_cons_self ..)
    have hT : SerOK T := ⟨hn.2, fun z hz => hl z (List.mem_cons_of_mem _ hz)⟩
    simp only [encW]
    rw [encW_ser w T hT, ← packR_single w c 21 i hi, ← packR_add]
    refine packR_congr w 21 _ _ fun t _ => ?_
    simp only [look]
    by_cases h : t = i
    · subst h; rw [if_pos rfl, if_pos rfl, look_none t T hn.1, Nat.add_zero]
    · rw [if_neg h, if_neg (Ne.symm h), Nat.zero_add]

theorem getD_take8 (b : List Nat) (j : Nat) (hj : j < 8) : (b.take 8).getD j 0 = b.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj]

/-- One row. -/
theorem row_eq (w : Nat) (b : List Nat) (s : List (Nat × Nat)) (hs : SerOK s) :
    packA w (b.take 8) * encW w s = packR w (fun t => b.getD (t / 21) 0 * look (t % 21) s) 168 := by
  rw [encW_ser w s hs, packA_mul]
  have hl : (b.take 8).length ≤ 8 := List.length_take_le 8 b
  rw [← packR_tail w _ (21 * (b.take 8).length) 168 (by omega) (fun t ht _ => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp)]
  refine packR_congr w 168 _ _ fun t ht => ?_
  rw [getD_take8 b (t / 21) (by omega)]

/-! ## The walk -/

/-- Take the profiles with gap `≥ low` into the running maximum. -/
def adv (i low : Nat) : List (Nat × Tail) → List Nat → List (Nat × Tail) × List Nat
  | [], best => ([], best)
  | (g, t) :: P, best =>
    if low ≤ g then adv i low P (vmax best (levels i t)) else ((g, t) :: P, best)

/-- The rows of one key: `Σ` of the level vector times the column series, packed. -/
def walk (w i n : Nat) (P0 : List (Nat × Tail)) :
    List (Nat × Tail) → List Nat → List (Nat × List (Nat × Nat)) → Nat
  | _, _, [] => 0
  | P, best, x :: rs =>
    if i = 0 then packA w ((bestZero P0 x.1 n).take 8) * encW w x.2 + walk w i n P0 P best rs
    else
      let st := adv i x.1 P best
      packA w (st.2.take 8) * encW w x.2 + walk w i n P0 st.1 st.2 rs

/-- `profilesFor` with the literal gaps. -/
def profilesF (q r : Nat) (caps : List Nat) (m eta' : Nat) : List (Nat × Tail) :=
  if q < m then [] else
  (gapOf m eta').reverse.filterMap fun g =>
    if m ≤ MAXM ∧ g ≤ MAXG then none
    else
      let c : Int := 4 * g - (caps.getD 0 0 / 4 : Nat) - 4 * eta'
      (small q r m c g).map fun t => (g, t)

/-- One key of the walk. -/
noncomputable def keyW (w q r : Nat) (caps : List Nat) (i M eta' : Nat) : Nat :=
  if (profilesF q r caps M eta').isEmpty then 0 else
    walk w i (CUT + 1 - min i CUT) (profilesF q r caps M eta') (profilesF q r caps M eta')
      (List.replicate (CUT + 1 - min i CUT) 0) (keyRows (binsD i) M eta')

/-- `partial[j][col]` of the `sieve` for all `j`, `col`: field `21 j + col`. -/
noncomputable def partialW (w q r : Nat) (caps : List Nat) (i : Nat) : Nat :=
  ((List.range 34).map fun M => ((List.range 3).map fun eta' => keyW w q r caps i M eta').sum).sum

/-! ## The running maximum -/

def stepF (i : Nat) (acc : List Nat) (e : Nat × Tail) : List Nat := vmax acc (levels i e.2)

theorem adv_eq (i low : Nat) : ∀ (P : List (Nat × Tail)) (best : List Nat),
    adv i low P best = (P.dropWhile (fun e => decide (low ≤ e.1)),
      (P.takeWhile (fun e => decide (low ≤ e.1))).foldl (stepF i) best)
  | [], best => rfl
  | (g, t) :: P, best => by
    simp only [adv]
    by_cases h : low ≤ g
    · rw [if_pos h, adv_eq i low P]
      simp [List.dropWhile_cons, List.takeWhile_cons, h, stepF]
    · rw [if_neg h]
      simp [List.dropWhile_cons, List.takeWhile_cons, h]

theorem takeWhile_split {α : Type} (p p' : α → Bool) (hp : ∀ x, p x = true → p' x = true) :
    ∀ l : List α, l.takeWhile p' = l.takeWhile p ++ (l.dropWhile p).takeWhile p'
  | [] => rfl
  | x :: l => by
    by_cases h : p x = true
    · simp [List.takeWhile_cons, List.dropWhile_cons, h, hp x h, takeWhile_split p p' hp l]
    · simp only [Bool.not_eq_true] at h
      simp [List.takeWhile_cons, List.dropWhile_cons, h]

theorem dropWhile_split {α : Type} (p p' : α → Bool) (hp : ∀ x, p x = true → p' x = true) :
    ∀ l : List α, l.dropWhile p' = (l.dropWhile p).dropWhile p'
  | [] => rfl
  | x :: l => by
    by_cases h : p x = true
    · simp [List.dropWhile_cons, h, hp x h, dropWhile_split p p' hp l]
    · simp only [Bool.not_eq_true] at h
      simp [List.dropWhile_cons, h]

/-- Gaps strictly decreasing. -/
def Dec (P : List (Nat × Tail)) : Prop := P.Pairwise fun a b => b.1 < a.1

theorem takeWhile_filter (low : Nat) : ∀ P : List (Nat × Tail), Dec P →
    P.takeWhile (fun e => decide (low ≤ e.1)) = P.filter (fun e => decide (low ≤ e.1))
  | [] => fun _ => rfl
  | e :: P => fun h => by
    unfold Dec at h
    rw [List.pairwise_cons] at h
    by_cases hl : low ≤ e.1
    · simp [List.takeWhile_cons, List.filter_cons, hl, takeWhile_filter low P h.2]
    · have : P.filter (fun e => decide (low ≤ e.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := h.1 x hx
        simp only [decide_eq_true_eq]
        omega
      simp [List.takeWhile_cons, List.filter_cons, hl, this]

/-- Lows strictly decreasing, below `L`. -/
def LowDesc : Nat → List (Nat × List (Nat × Nat)) → Prop
  | _, [] => True
  | L, x :: rs => x.1 < L ∧ LowDesc x.1 rs

theorem walk_pos (w i n : Nat) (hi : i ≠ 0) (P0 : List (Nat × Tail)) (hP : Dec P0) :
    ∀ (rs : List (Nat × List (Nat × Nat))) (L : Nat), LowDesc L rs → (∀ x ∈ rs, SerOK x.2) →
      walk w i n P0 (P0.dropWhile (fun e => decide (L ≤ e.1)))
          ((P0.takeWhile (fun e => decide (L ≤ e.1))).foldl (stepF i) (List.replicate n 0)) rs =
        packR w (fun t => (rs.map fun x => (bestAt i P0 x.1 n).getD (t / 21) 0 * look (t % 21) x.2).sum) 168
  | [], _, _, _ => by simp only [walk, List.map_nil, List.sum_nil]; exact (packR_zero w 168).symm
  | x :: rs, L, ⟨hx, hd⟩, hs => by
    have hle : ∀ e : Nat × Tail, decide (L ≤ e.1) = true → decide (x.1 ≤ e.1) = true := by
      intro e he; simp only [decide_eq_true_eq] at he ⊢; omega
    simp only [walk, if_neg hi]
    rw [adv_eq, ← dropWhile_split _ _ hle, ← List.foldl_append, ← takeWhile_split _ _ hle]
    rw [walk_pos w i n hi P0 hP rs x.1 hd fun y hy => hs y (List.mem_cons_of_mem _ hy)]
    have hb : (P0.takeWhile (fun e => decide (x.1 ≤ e.1))).foldl (stepF i) (List.replicate n 0) =
        bestAt i P0 x.1 n := by
      rw [takeWhile_filter x.1 P0 hP]; rfl
    rw [hb, row_eq w _ x.2 (hs x (List.mem_cons_self ..)), ← packR_add]
    rfl

theorem walk_zero (w n : Nat) (P0 : List (Nat × Tail)) (P : List (Nat × Tail)) (best : List Nat) :
    ∀ (rs : List (Nat × List (Nat × Nat))), (∀ x ∈ rs, SerOK x.2) →
      walk w 0 n P0 P best rs =
        packR w (fun t => (rs.map fun x => (bestZero P0 x.1 n).getD (t / 21) 0 * look (t % 21) x.2).sum) 168
  | [], _ => by simp only [walk, List.map_nil, List.sum_nil]; exact (packR_zero w 168).symm
  | x :: rs, hs => by
    simp only [walk, if_pos rfl]
    rw [walk_zero w n P0 P best rs fun y hy => hs y (List.mem_cons_of_mem _ hy),
      row_eq w _ x.2 (hs x (List.mem_cons_self ..)), ← packR_add]
    rfl

/-- The best vector of `partialRef` at row `low`. -/
def bestRef (i : Nat) (P : List (Nat × Tail)) (low n : Nat) : List Nat :=
  if i = 0 then bestZero P low n else bestAt i P low n

theorem walk_eq (w i n : Nat) (P0 : List (Nat × Tail)) (hP : Dec P0) (hlt : ∀ e ∈ P0, e.1 < 129)
    (rs : List (Nat × List (Nat × Nat))) (hd : LowDesc 129 rs) (hs : ∀ x ∈ rs, SerOK x.2) :
    walk w i n P0 P0 (List.replicate n 0) rs =
      packR w (fun t => (rs.map fun x => (bestRef i P0 x.1 n).getD (t / 21) 0 * look (t % 21) x.2).sum) 168 := by
  by_cases hi : i = 0
  · subst hi; rw [walk_zero w n P0 P0 _ rs hs]; rfl
  · have h1 : P0.dropWhile (fun e => decide (129 ≤ e.1)) = P0 := by
      cases P0 with
      | nil => rfl
      | cons e P =>
        have := hlt e (List.mem_cons_self ..)
        simp [List.dropWhile_cons, show ¬ 129 ≤ e.1 by omega]
    have h2 : P0.takeWhile (fun e => decide (129 ≤ e.1)) = [] := by
      cases P0 with
      | nil => rfl
      | cons e P =>
        have := hlt e (List.mem_cons_self ..)
        simp [List.takeWhile_cons, show ¬ 129 ≤ e.1 by omega]
    have := walk_pos w i n hi P0 hP rs 129 hd hs
    rw [h1, h2, List.foldl_nil] at this
    unfold bestRef
    simp only [if_neg hi]
    exact this

/-! ## Shapes -/

theorem asc_pairwise : ∀ l : List Nat, Asc l = true → l.Pairwise (· < ·)
  | [] => fun _ => List.Pairwise.nil
  | [a] => fun _ => List.pairwise_singleton _ a
  | a :: b :: t => fun h => by
    simp only [Asc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := asc_pairwise (b :: t) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with e | hx
      · omega
      · have := ih.1 x hx; omega
    · rw [List.pairwise_cons]; exact ih

theorem filterMap_dec (φ : Nat → Option (Nat × Tail)) (hφ : ∀ g x, φ g = some x → x.1 = g) :
    ∀ l : List Nat, l.Pairwise (fun a b => b < a) → Dec (l.filterMap φ)
  | [] => fun _ => List.Pairwise.nil
  | g :: l => fun h => by
    rw [List.pairwise_cons] at h
    have ih := filterMap_dec φ hφ l h.2
    unfold Dec
    rw [List.filterMap_cons]
    cases hg : φ g with
    | none => exact ih
    | some x =>
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih⟩
      obtain ⟨a, ha, hya⟩ := List.mem_filterMap.mp hy
      rw [hφ g x hg, hφ a y hya]
      exact h.1 a ha

theorem filterMap_lt (φ : Nat → Option (Nat × Tail)) (hφ : ∀ g x, φ g = some x → x.1 = g) (l : List Nat)
    (hl : ∀ g ∈ l, g < 129) : ∀ e ∈ l.filterMap φ, e.1 < 129 := by
  intro e he
  obtain ⟨a, ha, hea⟩ := List.mem_filterMap.mp he
  rw [hφ a e hea]; exact hl a ha

theorem profilesF_dec (q r : Nat) (caps : List Nat) (M e : Nat) (hM : M < 34) (he : e < 3) :
    Dec (profilesF q r caps M e) ∧ ∀ x ∈ profilesF q r caps M e, x.1 < 129 := by
  unfold profilesF
  by_cases hq : q < M
  · simp only [if_pos hq]; exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  · simp only [if_neg hq]
    have hφ : ∀ g x, (if M ≤ MAXM ∧ g ≤ MAXG then none
        else (small q r M (4 * g - (caps.getD 0 0 / 4 : Nat) - 4 * e) g).map fun t => (g, t)) = some x →
        x.1 = g := by
      intro g x h
      split at h
      · exact absurd h (by simp)
      · obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp h
        rw [← ht]
    refine ⟨filterMap_dec _ hφ _ ?_, filterMap_lt _ hφ _ ?_⟩
    · rw [List.pairwise_reverse]; exact asc_pairwise _ (gapTab_asc M hM e he)
    · intro g hg
      have := List.all_eq_true.mp (gapTab_lt M hM e he) g (List.mem_reverse.mp hg)
      simpa using this

theorem profilesF_eq (q r : Nat) (caps : List Nat) (M e : Nat) (hM : M < 34) (he : e < 3) :
    profilesFor q r caps M e = profilesF q r caps M e := by
  unfold profilesFor profilesF
  rw [gapList_eq M e hM he]

theorem keyRows_mem : ∀ (R : Rows) (M e : Nat) (y : Nat × List (Nat × Nat)),
    y ∈ keyRows R M e → ∃ x ∈ R, y ∈ x.2.2
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (M', e', r) :: R, M, e, y, h => by
    simp only [keyRows] at h
    split at h
    · exact ⟨(M', e', r), List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, hy⟩ := keyRows_mem R M e y h
      exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩

theorem ser_ok (i : Nat) (hi : i < 34) (M e : Nat) : ∀ y ∈ keyRows (binsD i) M e, SerOK y.2 := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := keyRows_mem _ M e y hy
  have h := shape i hi
  unfold shapeOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hx' := h.2 x hx
  have hy' := hx'.2 y hyx
  exact ⟨hy'.1, fun z hz => hy'.2 z hz⟩

theorem desc_lows : ∀ (B : Nat) (K : List (Nat × List (Nat × Nat))) (col : Nat),
    Desc B (colRow K col) = true → LowDesc B K
  | _, [], _, _ => trivial
  | B, x :: K, col, h => by
    simp only [colRow, List.map_cons, Desc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, desc_lows x.1 K col h.2⟩

theorem desc_mono : ∀ (B B' : Nat) (T : List (Nat × Nat)), Desc B T = true → B ≤ B' → Desc B' T = true
  | _, _, [], _, _ => rfl
  | B, B', (i, c) :: T, h, hB => by
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, h.2⟩

theorem sum_range_single (B : Nat → Nat) (i c : Nat) : ∀ N, i < N →
    ((List.range N).map fun l => B l * (if i = l then c else 0)).sum = B i * c
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hN : i = N
    · subst hN
      have : ((List.range i).map fun l => B l * (if i = l then c else 0)).sum = 0 := by
        apply sum_map_zero
        intro l hl
        rw [if_neg (by have := List.mem_range.mp hl; omega), Nat.mul_zero]
      simp only [this, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        if_true, Nat.zero_add, Nat.add_zero]
    · rw [sum_range_single B i c N (by omega)]
      simp [hN]

/-- A sum over all lows of a sparse row is a sum over its entries. -/
theorem sum_look (B : Nat → Nat) : ∀ (N : Nat) (T : List (Nat × Nat)), Desc N T = true →
    ((List.range N).map fun l => B l * look l T).sum = (T.map fun x => B x.1 * x.2).sum
  | N, [], _ => by
    simp only [look, Nat.mul_zero, List.map_nil, List.sum_nil]
    exact sum_map_zero _ _ fun _ _ => rfl
  | N, (i, c) :: T, h => by
    have h' := h
    simp only [Desc, Bool.and_eq_true, decide_eq_true_eq] at h'
    have hT : Desc N T = true := desc_mono i N T h'.2 (by omega)
    have split : ∀ l, B l * look l ((i, c) :: T) = B l * (if i = l then c else 0) + B l * look l T := by
      intro l
      simp only [look]
      by_cases hl : i = l
      · subst hl; rw [if_pos rfl, if_pos rfl, look_above i i T h'.2 (Nat.le_refl _)]; simp
      · rw [if_neg hl, if_neg hl]; simp
    rw [List.map_congr_left (fun l _ => split l)]
    rw [show ((List.range N).map fun l => B l * (if i = l then c else 0) + B l * look l T).sum =
        ((List.range N).map fun l => B l * (if i = l then c else 0)).sum +
        ((List.range N).map fun l => B l * look l T).sum from ?_]
    · rw [sum_range_single B i c N h'.1, sum_look B N T hT]
      simp
    · induction (List.range N) with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; omega

/-! ## The main part -/

/-- One key of `partialRef`, at field `t`. -/
def refKey (q r : Nat) (caps : List Nat) (i M eta' t : Nat) : Nat :=
  let P := profilesFor q r caps M eta'
  if P.isEmpty then 0 else
  ((List.range 129).map fun low =>
    let best := if i = 0 then bestZero P low (CUT + 1 - min i CUT) else bestAt i P low (CUT + 1 - min i CUT)
    best.getD (t / 21) 0 * bins i M eta' low (t % 21)).sum

theorem key_eq (w q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) (M e : Nat) (hM : M < 34) (he : e < 3) :
    keyW w q r caps i M e = packR w (fun t => refKey q r caps i M e t) 168 := by
  unfold keyW refKey
  rw [profilesF_eq q r caps M e hM he]
  obtain ⟨hP, hlt⟩ := profilesF_dec q r caps M e hM he
  have hd := desc_lows 129 _ 0 (good_spec i (binsD i) (binsD_good i hi) M e 0 hM he (by decide)).1
  by_cases hE : (profilesF q r caps M e).isEmpty = true
  · simp only [if_pos hE]; exact (packR_zero w 168).symm
  · simp only [if_neg hE]
    rw [walk_eq w i _ _ hP hlt _ hd (ser_ok i hi M e)]
    refine packR_congr w 168 _ _ fun t ht => ?_
    have hc : t % 21 < 21 := Nat.mod_lt _ (by decide)
    have hD := (good_spec i (binsD i) (binsD_good i hi) M e (t % 21) hM he hc).1
    have hR : ∀ B : Nat → Nat, ((List.range 129).map fun low => B low * bins i M e low (t % 21)).sum =
        ((keyRows (binsD i) M e).map fun x => B x.1 * look (t % 21) x.2).sum := by
      intro B
      rw [List.map_congr_left (fun low hl => by
        rw [bins_of_good i (binsD i) (binsD_good i hi) M e low (t % 21) hi hM he hc (List.mem_range.mp hl)])]
      unfold binsLook
      rw [sum_look B 129 _ hD]
      unfold colRow
      rw [List.map_map]
      rfl
    rw [hR]
    rfl

theorem partialW_eq (w q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) :
    partialW w q r caps i = packR w (fun t => partialRef q r caps i (t / 21) (t % 21)) 168 := by
  unfold partialW
  rw [List.map_congr_left (fun M hM => by
    rw [List.map_congr_left (fun e he => key_eq w q r caps i hi M e (List.mem_range.mp hM) (List.mem_range.mp he)),
      packR_sum])]
  rw [packR_sum]
  refine packR_congr w 168 _ _ fun t _ => ?_
  rfl

/-- A packing whose width-`0` sum fits in `w` bits reads back field by field. -/
theorem packed_field (w : Nat) (F : Nat → Nat) (hS : packR 0 F 168 < 2 ^ w) (t : Nat) (ht : t < 168) :
    fieldAt w (packR w F 168) t = F t :=
  field 168 w F (fun s hs => Nat.lt_of_le_of_lt (le_packR_zero 168 F s hs) hS) t ht

/-- Decoding: when the sum of the fields fits, each field is `partialRef`. -/
theorem partial_field (w q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34)
    (hS : partialW 0 q r caps i < 2 ^ w) (t : Nat) (ht : t < 168) :
    fieldAt w (partialW w q r caps i) t = partialRef q r caps i (t / 21) (t % 21) := by
  rw [partialW_eq w q r caps i hi]
  rw [partialW_eq 0 q r caps i hi] at hS
  exact packed_field w _ hS t ht

end Uniform2752RetainedFrontWalk
