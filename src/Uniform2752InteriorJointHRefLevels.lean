import Uniform2752InteriorBandSieveUpperRef
import Uniform2752InteriorBandLevelRound
import Uniform2752InteriorBandGridItem
import Uniform2752InteriorBandRequired
import Uniform2752InteriorBandGapRef
import Uniform2752InteriorBandEndsMissing
import Uniform2752InteriorBandSieveBound

/-! JointHRefLevels2752 (`M6`, JointHRefSoundness2752 §2.1). The reference
`small` and `levels` of `SieveUpperRef` against `Small.levelValue`.

Hypotheses: none beyond the arguments of each statement (`m ≤ q`,
`c.toNat ≤ 8 (q - m)`, the conditions under which `small` returns a tail).

- `small_toNat_eq`: `small` reads `c` only through `c.toNat` when `m ≤ q`.
- `small_spec`: the tail of `small` has the exact numerator `rawNum`, the
  exact denominator `rawDen` and the divisor `Small.divisor (4 g)`, and its
  length `k` keeps `m + k ≤ q` and `8 j < c` below `k`.
- `levels_bound`: every level `z ≤ k` of `Small.levelValue` is at most entry
  `min 7 (i+z) - min i 7` of `levels i tail` over `SCALE`. Below the cut each
  entry is `Cell.round` of the exact cell; the last entry is `Cell.tail` at
  the peak `levelsTop` stops at.
- `hrefPrices_pay`: one column of `Batch.grid_item` is paid by `hrefPrices`.
  Its premises `room`, `hK`, `den` and `live` are what `grid_item` and
  `small_spec` need; the caller discharges `room` from `menuRoom`.
- `hrefPrices_bill_le`: for `q ≤ 28`, the bill of a column over all `i ≤ q` is
  at most `HRef / SCALE` (short part through `extraRef`, long part through
  `partialRef`, both rounded up by `round_up`). -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandValue
set_option autoImplicit false

theorem falling_eq (r : ℕ) : ∀ n, falling r n = Small.fallNat r n
  | 0 => by simp [Uniform2752InteriorBandSieveUpperRef.falling, Small.fallNat]
  | n + 1 => by
    rw [Uniform2752InteriorBandSieveUpperRef.falling, falling_eq r n, Small.fallNat, Small.fallNat,
      prod_range_succ]

/-- What every tail of the `small` loop satisfies. -/
def LoopOK (q r m g : ℕ) (c : ℤ) (d : ℕ) (t : Tail) : Prop :=
  m + t.1 ≤ q ∧ (∀ j < t.1, 8 * j < c.toNat) ∧ ((g = 0 → c ≤ 0) → g = 0 → t.1 = 0) ∧ t.2.1 = d ∧
    t.2.2.1 = Small.fallNat r (m + t.1) * (3 * (4 * g)) ^ t.1 ∧
    t.2.2.2 = 2048 ^ (m + t.1) * ∏ j ∈ range t.1, (c.toNat - 8 * j)

theorem loop_spec (q r m g : ℕ) (c : ℤ) (d : ℕ) :
    ∀ (f k num den : ℕ), LoopOK q r m g c d (k, d, num, den) →
      LoopOK q r m g c d (smallLoop q r m g c d f k num den) := by
  intro f
  induction f with
  | zero => intro k num den h; exact h
  | succ f ih =>
    intro k num den h
    obtain ⟨hq, hlt, h0, -, hnum, hden⟩ := h
    simp only at hq hlt h0 hnum hden
    unfold smallLoop
    split
    · rename_i cond
      obtain ⟨c8, mq⟩ := cond
      dsimp only
      split
      · exact ⟨hq, hlt, h0, rfl, hnum, hden⟩
      · apply ih
        have ct : (c - 8 * k).toNat = c.toNat - 8 * k := by omega
        refine ⟨by simp only; omega, ?_, ?_, rfl, ?_, ?_⟩
        · intro j hj
          simp only at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hlt j hj
          · subst hj; omega
        · intro hg g0
          have := hg g0
          omega
        · simp only
          rw [hnum, show m + (k + 1) = m + k + 1 by omega, Small.fallNat, Small.fallNat,
            prod_range_succ, show r - m - k = r - (m + k) by omega]
          ring
        · simp only
          rw [hden, prod_range_succ, show m + (k + 1) = m + k + 1 by omega, ct, Uniform2752InteriorBandSieveUpperRef.B]
          ring
    · exact ⟨hq, hlt, h0, rfl, hnum, hden⟩

theorem loop_nonpos (q r m g : ℕ) (c : ℤ) (d : ℕ) (hc : c ≤ 0) :
    ∀ f num den, smallLoop q r m g c d f 0 num den = (0, d, num, den) := by
  intro f num den
  cases f with
  | zero => rfl
  | succ f =>
    unfold smallLoop
    rw [if_neg (by omega)]

theorem small_toNat_eq (q R m : ℕ) (c : ℤ) (g : ℕ) (hm : m ≤ q) :
    small q R m c g = small q R m (c.toNat : ℤ) g := by
  rcases le_or_gt 0 c with h | h
  · rw [Int.toNat_of_nonneg h]
  · have z : (c.toNat : ℤ) = 0 := by omega
    rw [z]
    unfold small
    rw [if_neg (by omega), if_neg (by omega)]
    dsimp only
    rw [loop_nonpos _ _ _ _ _ _ h.le, loop_nonpos _ _ _ _ _ _ le_rfl]

theorem small_spec (q R m : ℕ) (c : ℤ) (g : ℕ)
    (hm : m ≤ q) (hc : c.toNat ≤ 8 * (q - m)) :
    ∃ tail, small q R m c g = some tail ∧
      m + tail.1 ≤ q ∧
      (∀ j < tail.1, 8 * j < c.toNat) ∧
      ((g = 0 → c ≤ 0) → g = 0 → tail.1 = 0) ∧
      tail.2.1 = Small.divisor (4 * g) ∧
      tail.2.2.1 = Small.rawNum R m tail.1 (4 * g) ∧
      tail.2.2.2 = Small.rawDen m tail.1 c.toNat := by
  unfold small
  rw [if_neg (by omega)]
  refine ⟨_, rfl, ?_⟩
  have init : LoopOK q R m g c (max 1 (4 * g * T)) (0, max 1 (4 * g * T),
      Uniform2752InteriorBandSieveUpperRef.falling R m, Uniform2752InteriorBandSieveUpperRef.B ^ m) :=
    ⟨by simp only; omega, fun j hj => absurd hj (by simp), fun _ _ => rfl, rfl,
      by simp [falling_eq], by simp [Uniform2752InteriorBandSieveUpperRef.B]⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := loop_spec q R m g c _ q 0 _ _ init
  refine ⟨a1, a2, a3, ?_, ?_, ?_⟩
  · rw [a4]; unfold Small.divisor T; ring_nf
  · rw [a5]; unfold Small.rawNum; ring
  · rw [a6]; rfl

/-! ### `levels` -/

section
variable (R m k N c i : ℕ)

theorem scale_pos : 0 < SCALE := by unfold SCALE; positivity

theorem top_spec :
    ∀ (f l a b : ℕ), Small.Cell R m k N c i l a b → k ≤ l + f →
      ∃ lt a' b', l ≤ lt ∧ Small.Cell R m k N c i lt a' b' ∧
        (∀ j, l ≤ j → j < lt → Small.ratioDen N j ≤ Small.ratioNum k i j) ∧
        Small.ratioNum k i lt ≤ Small.ratioDen N lt ∧
        levelsTop i k (Small.divisor N) f l a b = cdiv (a' * SCALE) b' := by
  intro f
  induction f with
  | zero =>
    intro l a b h hk
    refine ⟨l, a, b, le_rfl, h, fun j h1 h2 => absurd h2 (by omega), ?_, rfl⟩
    unfold Small.ratioNum
    rw [show k - l = 0 by omega]
    simp
  | succ f ih =>
    intro l a b h hk
    unfold levelsTop
    split
    · rename_i lk
      dsimp only
      split
      · rename_i stop
        exact ⟨l, a, b, le_rfl, h, fun j h1 h2 => absurd h2 (by omega), stop, rfl⟩
      · rename_i go
        obtain ⟨lt, a', b', hl, hc, hb, hs, he⟩ := ih (l + 1) _ _ h.step (by omega)
        refine ⟨lt, a', b', by omega, hc, ?_, hs, he⟩
        intro j h1 h2
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e
          exact le_of_lt (not_le.mp go)
        · exact hb j e h2
    · rename_i lk
      refine ⟨l, a, b, le_rfl, h, fun j h1 h2 => absurd h2 (by omega), ?_, rfl⟩
      unfold Small.ratioNum
      rw [show k - l = 0 by omega]
      simp

theorem top_bound (l a b : ℕ) (h : Small.Cell R m k N c i l a b) (hl : l = 7 - i)
    (z : ℕ) (sat : 7 ≤ i + z) :
    Small.levelValue R m k N c i z ≤
      (levelsTop i k (Small.divisor N) k l a b : ℚ) / SCALE := by
  obtain ⟨lt, a', b', hlt, hc, hb, hs, he⟩ := top_spec R m k N c i k l a b h (by omega)
  rw [he]
  exact hc.tail SCALE (scale_pos) (fun j h1 h2 => hb j (by omega) h2) hs z sat

theorem low_bound :
    ∀ (f l a b : ℕ), Small.Cell R m k N c i l a b → f + l = CUT → (i + l ≤ 7 ∨ l = 0) →
      ∀ z, l ≤ z → z ≤ k →
        Small.levelValue R m k N c i z ≤
          (((levelsLow i k (Small.divisor N) f l a b).getD
            (min 7 (i + z) - min i 7 - l) 0 : ℕ) : ℚ) / SCALE := by
  intro f
  induction f with
  | zero =>
    intro l a b h hf hil z hz hzk
    unfold CUT at hf
    unfold levelsLow
    have i0 : i = 0 := by omega
    rw [show min 7 (i + z) - min i 7 - l = 0 by omega]
    exact top_bound R m k N c i l a b h (by omega) z (by omega)
  | succ f ih =>
    intro l a b h hf hil z hz hzk
    unfold levelsLow
    split
    · rename_i below
      unfold CUT at below
      dsimp only
      split
      · rename_i kl
        rw [show z = l by omega, show min 7 (i + l) - min i 7 - l = 0 by omega]
        exact h.round SCALE scale_pos
      · rename_i kl
        rcases Nat.eq_or_lt_of_le hz with e | e
        · subst e
          rw [show min 7 (i + l) - min i 7 - l = 0 by omega]
          exact h.round SCALE scale_pos
        · rw [show min 7 (i + z) - min i 7 - l = (min 7 (i + z) - min i 7 - (l + 1)) + 1 by omega,
            List.getD_cons_succ, show k + 1 - (l + 1) = k - l by omega]
          exact ih (l + 1) _ _ h.step (by omega) (by omega) z e hzk
    · rename_i above
      unfold CUT at above
      have hl : l = 7 - i := by omega
      rw [show min 7 (i + z) - min i 7 - l = 0 by omega]
      exact top_bound R m k N c i l a b h hl z (by omega)

end

theorem low_length (i k d : ℕ) :
    ∀ (f l a b : ℕ), f + l = CUT → (i + l ≤ 7 ∨ l = 0) →
      (levelsLow i k d f l a b).length = 8 - min i 7 - l := by
  intro f
  induction f with
  | zero =>
    intro l a b hf hil
    unfold CUT at hf
    unfold levelsLow
    simp only [List.length_singleton]
    omega
  | succ f ih =>
    intro l a b hf hil
    unfold levelsLow
    split
    · rename_i below
      unfold CUT at below hf
      dsimp only
      split
      · simp only [List.length_cons, List.length_replicate]
        unfold CUT
        omega
      · simp only [List.length_cons]
        rw [ih (l + 1) _ _ (by unfold CUT; omega) (by omega)]
        omega
    · rename_i above
      unfold CUT at above
      simp only [List.length_singleton]
      omega

theorem levels_length (i : ℕ) (t : Tail) : (levels i t).length = 8 - min i 7 := by
  unfold levels
  have := low_length i t.1 t.2.1 CUT 0 t.2.2.1 t.2.2.2 rfl (Or.inr rfl)
  omega

theorem levels_bound (q R m : ℕ) (c : ℤ) (g : ℕ) (tail : Tail)
    (hSmall : small q R m c g = some tail)
    (hm : m ≤ q) (hc : c.toNat ≤ 8 * (q - m))
    (i z : ℕ) (hz : z ≤ tail.1) :
    Small.levelValue R m tail.1 (4 * g) c.toNat i z ≤
      (((levels i tail).getD (min 7 (i + z) - min i 7) 0 : ℕ) : ℚ) / (SCALE : ℚ) := by
  obtain ⟨t, ht, -, hok, -, hd, hnum, hden⟩ := small_spec q R m c g hm hc
  have e : t = tail := Option.some.inj (ht.symm.trans hSmall)
  subst e
  obtain ⟨k, d, num, den⟩ := t
  simp only at hok hd hnum hden hz ⊢
  subst hd hnum hden
  have cell := Small.init_cell (R := R) (m := m) (N := 4 * g) (i := i) hok
  have := low_bound R m k (4 * g) c.toNat i CUT 0 _ _ cell (by rfl) (Or.inr rfl) z (Nat.zero_le _) hz
  rw [Nat.sub_zero] at this
  exact this

/-! ### The single-column prices -/

section
open Uniform2752InteriorBandSieveShortRef (menuOf capsOf BinKey)
open Uniform2752InteriorBandSieveBinsRef (maxGap gapList)
open scoped Classical
noncomputable section

/-- The long row at `low`: `bestZero` with no deletions, else `bestAt`. -/
def bestRow (q R : ℕ) (caps : List ℕ) (i m e low : ℕ) : List ℕ :=
  if i = 0 then bestZero (profilesFor q R caps m e) low (8 - min i 7)
  else bestAt i (profilesFor q R caps m e) low (8 - min i 7)

/-- One column of the reference sieve as `Prices q i`: short bins read `mxOf`,
long rows read `bestZero` (no deletions) or `bestAt`. -/
def hrefPrices (q R : ℕ) (caps : List ℕ) (col h i : ℕ) : Prices q i where
  short k :=
    if k.2.1.length = i ∧ k.2.2.2.1 = col ∧ i ≤ h then
      ((k.2.2.2.2 * (mxOf q R i (menuOf caps k)).getD (h - i) 0 : ℕ) : ℚ) /
        ((91 * 26 ^ i * SCALE : ℕ) : ℚ)
    else 0
  long gk low :=
    if gk.2.2 = col ∧ min i 7 ≤ h ∧ low ≤ maxGap gk.1 gk.2.1 then
      (((bestRow q R caps i gk.1 gk.2.1 low).getD (h - min i 7) 0 : ℕ) : ℚ) /
        ((26 ^ i * SCALE : ℕ) : ℚ)
    else 0
  short_nn _ _ := by split_ifs <;> positivity
  long_nn _ _ _ := by split_ifs <;> positivity
  stop _ _ _ hgt := if_neg (fun h => not_le_of_gt hgt h.2.2)

theorem zipWith_max_getD : ∀ (a b : List ℕ) (j : ℕ), j < a.length → j < b.length →
    (List.zipWith max a b).getD j 0 = max (a.getD j 0) (b.getD j 0)
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | x :: a, y :: b, 0, _, _ => by simp
  | x :: a, y :: b, j + 1, ha, hb => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact zipWith_max_getD a b j (by simpa using ha) (by simpa using hb)

theorem getD_replicate_zero : ∀ (n j : ℕ), (List.replicate n 0).getD j 0 = 0
  | 0, j => by simp
  | n + 1, 0 => by simp [List.replicate_succ]
  | n + 1, j + 1 => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_replicate_zero n j

theorem getD_append_zeros : ∀ (l : List ℕ) (n j : ℕ),
    (l ++ List.replicate n 0).getD j 0 = l.getD j 0
  | [], n, j => by rw [List.nil_append, getD_replicate_zero]; simp
  | a :: l, n, 0 => by simp
  | a :: l, n, j + 1 => by
    rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_append_zeros l n j

/-- The coordinatewise maximum of a fold dominates the start and every item. -/
theorem fold_max_ge {δ : Type} (f : δ → List ℕ) (n : ℕ) (hf : ∀ x, n ≤ (f x).length) :
    ∀ (L : List δ) (acc : List ℕ), acc.length = n →
      (L.foldl (fun acc x => List.zipWith max acc (f x)) acc).length = n ∧
      ∀ j < n, acc.getD j 0 ≤ (L.foldl (fun acc x => List.zipWith max acc (f x)) acc).getD j 0 ∧
        ∀ x ∈ L, (f x).getD j 0 ≤ (L.foldl (fun acc x => List.zipWith max acc (f x)) acc).getD j 0
  | [], acc, h => ⟨h, fun j _ => ⟨le_rfl, fun x hx => absurd hx (by simp)⟩⟩
  | y :: L, acc, h => by
    have len : (List.zipWith max acc (f y)).length = n := by
      rw [List.length_zipWith, h]; exact min_eq_left (hf y)
    obtain ⟨l2, ih⟩ := fold_max_ge f n hf L _ len
    refine ⟨l2, fun j hj => ?_⟩
    obtain ⟨a1, a2⟩ := ih j hj
    have e := zipWith_max_getD acc (f y) j (by omega) (by have := hf y; omega)
    rw [List.foldl_cons]
    refine ⟨le_trans (by rw [e]; exact le_max_left _ _) a1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (by rw [e]; exact le_max_right _ _) a1
    · exact a2 x hx

theorem terms_le_mxOf (q R i : ℕ) (menu : List (ℕ × ℕ × ℤ)) (x : ℕ × ℕ × ℤ) (hx : x ∈ menu)
    (j : ℕ) (hj : j < CUT + 1 - i) :
    (terms q R i x.1 x.2.1 x.2.2).getD j 0 ≤ (mxOf q R i menu).getD j 0 := by
  have hf : ∀ y : ℕ × ℕ × ℤ, CUT + 1 - i ≤
      (terms q R i y.1 y.2.1 y.2.2 ++ List.replicate (CUT + 1 - i) 0).length := by
    intro y; simp
  obtain ⟨-, h⟩ := fold_max_ge (fun y : ℕ × ℕ × ℤ =>
    terms q R i y.1 y.2.1 y.2.2 ++ List.replicate (CUT + 1 - i) 0) (CUT + 1 - i) hf menu
    (List.replicate (CUT + 1 - i) 0) (by simp)
  have := (h j hj).2 x hx
  rwa [getD_append_zeros] at this

/-! ### Bin keys delete at most `MAXM` arcs -/

section
open Uniform2752InteriorBandSieveShortRef

theorem mem_dedup_sub {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α), a ∈ dedup l → a ∈ l
  | [], a, h => by simp [dedup] at h
  | x :: xs, a, h => by
    unfold dedup at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedup_sub xs a h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedup_sub xs a h)

theorem subs_length : ∀ (l c : List ℕ), c ∈ subs l → c.length ≤ l.length
  | [], c, h => by simp [subs] at h; simp [h]
  | x :: xs, c, h => by
    unfold subs at h
    rcases List.mem_append.mp h with h | h
    · have := subs_length xs c h; simp; omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      have := subs_length xs d hd; simp; omega

theorem insertSorted_length (a : ℕ) : ∀ l : List ℕ, (insertSorted a l).length = l.length + 1
  | [] => rfl
  | b :: bs => by
    unfold insertSorted
    split
    · rfl
    · simp [insertSorted_length a bs]

theorem sortNat_length : ∀ l : List ℕ, (sortNat l).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := sortNat_length l
    unfold sortNat at ih ⊢
    rw [List.foldr_cons, insertSorted_length, ih, List.length_cons]

theorem chains_length : ∀ (d a b : ℕ) (z : Bool) (p : List ℕ), p ∈ chains d a b z → p.length ≤ d
  | 0, a, b, z, p, h => by simp [chains] at h; simp [h]
  | d + 1, a, b, z, p, h => by
    unfold chains at h
    rcases List.mem_cons.mp h with h | h
    · simp [h]
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      split at hj
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hj
        have := chains_length d _ _ _ p' hp'
        simp; omega
      · simp at hj

theorem binKeys_len (k : BinKey) (hk : k ∈ binKeys) : k.2.1.length ≤ MAXM := by
  have h1 := mem_dedup_sub _ _ hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
  obtain ⟨p, hp, hpr⟩ := List.mem_flatMap.mp he
  obtain ⟨r, hd, rfl⟩ := List.mem_map.mp hpr
  unfold deleteRef at hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have hp' := (List.mem_filter.mp (List.mem_filter.mp hp).1).1
  have l1 := chains_length _ _ _ _ _ hp'
  have l2 := subs_length _ _ hc
  have l3 : (canDel p).length ≤ p.length := List.length_filter_le _ _
  simp only [sortNat_length, List.length_map]
  omega

theorem keys_empty {i : ℕ} (hi : MAXM < i) : keys i = ∅ := by
  unfold keys
  refine Finset.filter_false_of_mem fun k hk e => ?_
  have := binKeys_len k (List.mem_toFinset.mp hk)
  omega

end

theorem ends_eq {S : Finset Arc} (v : Profile.Valid S) : Small.eta (gaps S) = endsOf S := by
  have e := Profile.ends v.2.1
  unfold gaps
  rw [e]
  rfl

theorem gaps_card (S : Finset Arc) : (gaps S).card = 4 * (missing S).card := by
  unfold gaps
  rw [depth_nine, Nat.mul_comm]

theorem maxGap_ge (m e g : ℕ) (hg : g ∈ gapList m e) : g ≤ maxGap m e := by
  have := Uniform2752InteriorBandSieveBound.le_foldl_max id (gapList m e) 0 g hg
  rwa [List.map_id] at this

/-- `M6` item payment for one column (`Batch.grid_item`). `live` and `den` are
the premises of `grid_item`; `room` is `menuRoom` for the batch's profile. -/
theorem hrefPrices_pay {ι : Type} {g : Family ι} {J : Finset ι} {x : ι → Arc}
    (b : g.Batch J x) {q R i : ℕ} (K : ℕ → ℕ)
    {p : Pick i} (hDel : Deletes (restOf p) p)
    (hValid : Profile.Valid p.1) (hSize : p.1.card ≤ q)
    (hSkip : ¬ (p.1.card = 3 ∧ (missing p.1).card = 0))
    (hImg : b.fixed.image x = p.1)
    (hG : b.G = gaps p.1)
    (room : Small.FirstLists.required K q p.1 ≤ 8 * (q - p.1.card))
    (hK : b.k = ((small q R p.1.card (Small.FirstLists.required K q p.1 : ℤ)
      (missing p.1).card).map Prod.fst).getD 0)
    (den : b.denom = ↑(∏ j ∈ range b.k, (Small.FirstLists.required K q p.1 - 8 * j)))
    (live : b.G.card = 0 → b.k = 0)
    {r : ℚ} (up : r ≤ (R : ℚ)) {z : ℕ} (hz : z ≤ b.k) :
    (Nat.choose (i + z) i : ℚ) * (b.lists r).price z / 26 ^ (i + z) ≤
      (hrefPrices q R (capsOf q K) (Profile.col p.1) (min 7 (i + z)) i).rate (restOf p)
        (code p).1 := by
  set creq := Small.FirstLists.required K q p.1 with hcreq
  obtain ⟨t, ht, -, -, -, -, -, -⟩ := small_spec q R p.1.card (creq : ℤ) (missing p.1).card hSize
    (by simpa using room)
  have hk : b.k = t.1 := by rw [hK, ht]; rfl
  have fc : b.fixed.card = p.1.card := by rw [← hImg, card_image_of_injOn b.inj]
  have gc : b.G.card = 4 * (missing p.1).card := by rw [hG, gaps_card]
  have bound : Small.levelValue R b.fixed.card b.k b.G.card creq i z ≤
      (((levels i t).getD (min 7 (i + z) - min i 7) 0 : ℕ) : ℚ) / (SCALE : ℚ) := by
    have := levels_bound q R p.1.card (creq : ℤ) (missing p.1).card t ht hSize (by simpa using room)
      i z (by rw [← hk]; exact hz)
    rw [Int.toNat_natCast] at this
    rw [fc, gc, hk]
    exact this
  have rem := remains hDel hValid
  refine b.grid_item _ hDel hValid hSize hSkip hImg up creq z hz live den (capsOf q K) ?_ ?_
  · intro hs hm36 k hk' hcol hmem
    have klen : k.2.1.length = i := (mem_filter.mp hk').2
    have i5 : i ≤ 5 := by have := rem.size; omega
    have short : creq = (need (capsOf q K) p.1).toNat := by
      rw [hcreq]; unfold Small.FirstLists.required; rw [if_pos ⟨hs, hm36⟩]
    have tm : terms q R i p.1.card (missing p.1).card (need (capsOf q K) p.1) = levels i t := by
      unfold terms
      rw [small_toNat_eq q R _ _ _ hSize, ← short, ht]
    have mx := terms_le_mxOf q R i (menuOf (capsOf q K) k) _ hmem (min 7 (i + z) - i)
      (by unfold CUT; omega)
    simp only at mx
    rw [tm, show min 7 (i + z) - i = min 7 (i + z) - min i 7 by omega] at mx
    unfold Family.Batch.gridRate
    show _ ≤ (if k.2.1.length = i ∧ k.2.2.2.1 = Profile.col p.1 ∧ i ≤ min 7 (i + z) then _ else _)
    rw [if_pos ⟨klen, hcol, by omega⟩]
    have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
    rw [show min 7 (i + z) - i = min 7 (i + z) - min i 7 by omega]
    push_cast
    have key : Small.levelValue R b.fixed.card b.k b.G.card creq i z ≤
        ((mxOf q R i (menuOf (capsOf q K) k)).getD (min 7 (i + z) - min i 7) 0 : ℚ) / SCALE :=
      bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast mx) sp.le)
    calc (k.2.2.2.2 : ℚ) / 91 * (Small.levelValue R b.fixed.card b.k b.G.card creq i z / 26 ^ i)
        ≤ (k.2.2.2.2 : ℚ) / 91 *
          (((mxOf q R i (menuOf (capsOf q K) k)).getD (min 7 (i + z) - min i 7) 0 : ℚ) / SCALE
            / 26 ^ i) := by gcongr
      _ = _ := by field_simp
  · intro hL l hl hi0
    have ea := ends_eq hValid
    have gm : (missing p.1).card ∈ gapList p.1.card (endsOf p.1) := gap_mem hValid hSkip
    have long : creq = (4 * ((missing p.1).card : ℤ) - (((capsOf q K).getD 0 0 / 4 : ℕ) : ℤ) -
        4 * (endsOf p.1 : ℤ)).toNat := by
      rw [hcreq]; unfold Small.FirstLists.required; rw [if_neg hL, ea]; omega
    have sm : small q R p.1.card (4 * ((missing p.1).card : ℤ) - (((capsOf q K).getD 0 0 / 4 : ℕ) : ℤ) -
        4 * (endsOf p.1 : ℤ)) (missing p.1).card = some t := by
      rw [small_toNat_eq q R _ _ _ hSize, ← long, ht]
    have mem : ((missing p.1).card, t) ∈ profilesFor q R (capsOf q K) p.1.card (endsOf p.1) := by
      unfold profilesFor
      rw [if_neg (by omega)]
      refine List.mem_filterMap.mpr ⟨(missing p.1).card, List.mem_reverse.mpr gm, ?_⟩
      rw [if_neg (by unfold Uniform2752InteriorBandSieveShortRef.MAXM Uniform2752InteriorBandSieveShortRef.MAXG; omega)]
      dsimp only
      rw [sm]
      rfl
    have gmax := maxGap_ge _ _ _ gm
    unfold Family.Batch.gridRate
    show _ ≤ (if (p.1.card, endsOf p.1, Profile.col p.1).2.2 = Profile.col p.1 ∧
      min i 7 ≤ min 7 (i + z) ∧ l ≤ maxGap (p.1.card, endsOf p.1, Profile.col p.1).1
        (p.1.card, endsOf p.1, Profile.col p.1).2.1 then _ else _)
    rw [if_pos ⟨rfl, by omega, by simp only; omega⟩]
    have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
    have row : (levels i t).getD (min 7 (i + z) - min i 7) 0 ≤
        (bestRow q R (capsOf q K) i p.1.card (endsOf p.1) l).getD (min 7 (i + z) - min i 7) 0 := by
      unfold bestRow
      split
      · rename_i i0
        subst i0
        rw [hi0 rfl]
        unfold bestZero
        cases hf : (profilesFor q R (capsOf q K) p.1.card (endsOf p.1)).find?
            (fun e => e.1 == (missing p.1).card) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf _ mem
          simp at this
        | some e =>
          have em := List.mem_of_find?_eq_some hf
          have e1 := List.find?_some hf
          simp only [beq_iff_eq] at e1
          unfold profilesFor at em
          rw [if_neg (by omega)] at em
          obtain ⟨g', -, hg'⟩ := List.mem_filterMap.mp em
          split at hg'
          · exact absurd hg' (by simp)
          dsimp only at hg'
          obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hg'
          simp only at e1
          subst e1
          rw [sm, Option.some.injEq] at ht'
          subst ht'
          exact le_rfl
      · rename_i i0
        unfold bestAt
        have hf : ∀ e : ℕ × Tail, 8 - min i 7 ≤ (levels i e.2).length := fun e =>
          (levels_length i e.2).ge
        obtain ⟨-, h⟩ := fold_max_ge (fun e : ℕ × Tail => levels i e.2) (8 - min i 7) hf
          ((profilesFor q R (capsOf q K) p.1.card (endsOf p.1)).filter fun e => decide (l ≤ e.1))
          (List.replicate (8 - min i 7) 0) (by simp)
        exact (h _ (by omega)).2 _ (List.mem_filter.mpr ⟨mem, by simp only [decide_eq_true_eq]; omega⟩)
    have key : Small.levelValue R b.fixed.card b.k b.G.card creq i z ≤
        ((bestRow q R (capsOf q K) i p.1.card (endsOf p.1) l).getD
          (min 7 (i + z) - min i 7) 0 : ℚ) / SCALE :=
      bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast row) sp.le)
    push_cast
    calc Small.levelValue R b.fixed.card b.k b.G.card creq i z / 26 ^ i
        ≤ ((bestRow q R (capsOf q K) i p.1.card (endsOf p.1) l).getD
          (min 7 (i + z) - min i 7) 0 : ℚ) / SCALE / 26 ^ i := by gcongr
      _ = _ := by field_simp

/-! ### The bill of one column -/

theorem dedup_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, (Uniform2752InteriorBandSieveShortRef.dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold Uniform2752InteriorBandSieveShortRef.dedup
    split
    · exact dedup_nodup xs
    · rename_i h
      refine List.nodup_cons.mpr ⟨fun m => h ?_, dedup_nodup xs⟩
      exact List.elem_iff.mpr (mem_dedup_sub xs x m)

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, sum_range_succ]
    simp

theorem filter_map_sum {α : Type} (l : List α) (p : α → Bool) (G : α → ℕ) :
    ((l.filter p).map G).sum = (l.map fun k => if p k then G k else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split <;> simp_all

theorem foldl_max_le (b : ℕ) : ∀ (l : List ℕ) (a : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], a, ha, _ => ha
  | y :: l, a, ha, hl => foldl_max_le b l _ (max_le ha (hl y List.mem_cons_self))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem maxGap_le (m e : ℕ) : maxGap m e ≤ 128 := by
  unfold maxGap
  refine foldl_max_le 128 _ 0 (by omega) fun x hx => ?_
  have := List.mem_range.mp (List.mem_filter.mp hx).1
  omega

theorem bestRow_nil (q R : ℕ) (caps : List ℕ) (i m e low j : ℕ)
    (h : profilesFor q R caps m e = []) : (bestRow q R caps i m e low).getD j 0 = 0 := by
  unfold bestRow bestZero bestAt
  rw [h]
  split <;> simp [getD_replicate_zero]

variable (q R : ℕ) (caps : List ℕ) (col h : ℕ)

theorem den_eq (i : ℕ) : ((91 * 26 ^ i * SCALE : ℕ) : ℚ) =
    ((Uniform2752InteriorBandSieveBinsRef.FAR * Uniform2752InteriorBandSieveBinsRef.NEAR *
      Uniform2752InteriorBandSieveUpperRef.T ^ i : ℕ) : ℚ) * (SCALE : ℚ) := by
  unfold Uniform2752InteriorBandSieveBinsRef.FAR Uniform2752InteriorBandSieveBinsRef.NEAR
    Uniform2752InteriorBandSieveUpperRef.T
  push_cast; ring

theorem round_le (x i : ℕ) : (x : ℚ) / ((91 * 26 ^ i * SCALE : ℕ) : ℚ) ≤
    (ceildiv x (Uniform2752InteriorBandSieveBinsRef.FAR * Uniform2752InteriorBandSieveBinsRef.NEAR *
      Uniform2752InteriorBandSieveUpperRef.T ^ i) : ℚ) / SCALE := by
  rw [den_eq, ← div_div]
  have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
  refine div_le_div_of_nonneg_right ?_ sp.le
  exact Later.Fees.round_up x _ (by
    unfold Uniform2752InteriorBandSieveBinsRef.FAR Uniform2752InteriorBandSieveBinsRef.NEAR
      Uniform2752InteriorBandSieveUpperRef.T; positivity)

theorem short_eq (i : ℕ) :
    ∑ k ∈ keys i, (coefficient k : ℚ) * (hrefPrices q R caps col h i).short k =
      (extraRef q R caps i h col : ℚ) / ((91 * 26 ^ i * SCALE : ℕ) : ℚ) := by
  have nd : Uniform2752InteriorBandSieveShortRef.binKeys.Nodup := dedup_nodup _
  unfold keys extraRef
  rw [Finset.sum_filter, filter_map_sum, ← List.sum_toFinset _ nd, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, hrefPrices, coefficient, Bool.and_eq_true, beq_iff_eq]
  by_cases a : k.2.1.length = i <;> by_cases b : k.2.2.2.1 = col <;> by_cases c : i ≤ h <;>
    simp only [a, b, c, and_self, and_true, true_and, and_false, false_and, if_true, if_false,
      not_true_eq_false, zero_div, mul_zero, Nat.cast_zero]
  all_goals first | rfl | (push_cast; ring) | simp_all

/-- One summand of `partialRef`. -/
def cellF (i j M e l : ℕ) : ℕ :=
  (bestRow q R caps i M e l).getD j 0 * Uniform2752InteriorBandSieveBinsRef.bins i M e l col

theorem partial_eq (i j : ℕ) :
    partialRef q R caps i j col =
      ∑ M ∈ range 34, ∑ e ∈ range 3, ∑ l ∈ range 129, cellF q R caps col i j M e l := by
  unfold partialRef
  rw [list_sum_range]
  refine sum_congr rfl fun M _ => ?_
  rw [list_sum_range]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  split
  · rename_i hE
    have hn := List.isEmpty_iff.mp hE
    symm
    refine sum_eq_zero fun l _ => ?_
    unfold cellF
    rw [bestRow_nil _ _ _ _ _ _ _ _ hn, zero_mul]
  · rw [list_sum_range]
    refine sum_congr rfl fun l _ => ?_
    unfold cellF bestRow
    rfl

theorem long_le (hq : q ≤ 28) (i : ℕ) :
    ∑ gk ∈ domain q i, longBill i (hrefPrices q R caps col h i).long gk ≤
      (if min i 7 ≤ h then
        (partialRef q R caps i (h - min i 7) col : ℚ) / ((91 * 26 ^ i * SCALE : ℕ) : ℚ)
      else 0) := by
  split
  · rename_i hih
    have Fnn : ∀ M e l, 0 ≤ (cellF q R caps col i (h - min i 7) M e l : ℚ) /
        ((91 * 26 ^ i * SCALE : ℕ) : ℚ) := fun _ _ _ => by positivity
    have term : ∀ gk ∈ domain q i, longBill i (hrefPrices q R caps col h i).long gk ≤
        if gk.2.2 = col then ∑ l ∈ range 129, (cellF q R caps col i (h - min i 7) gk.1 gk.2.1 l : ℚ) /
          ((91 * 26 ^ i * SCALE : ℕ) : ℚ) else 0 := by
      intro gk _
      unfold longBill
      split
      · rename_i hc
        calc _ = ∑ l ∈ range (maxGap gk.1 gk.2.1 + 1),
              (cellF q R caps col i (h - min i 7) gk.1 gk.2.1 l : ℚ) /
                ((91 * 26 ^ i * SCALE : ℕ) : ℚ) := by
              refine sum_congr rfl fun l hl => ?_
              have hl' := mem_range.mp hl
              dsimp only [hrefPrices]
              rw [if_pos ⟨hc, hih, by omega⟩, hc]
              unfold row cellF
              have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
              push_cast
              field_simp
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg
              (fun x hx => mem_range.mpr (by
                have := mem_range.mp hx; have := maxGap_le gk.1 gk.2.1; omega))
              (fun _ _ _ => Fnn _ _ _)
      · rename_i hc
        apply le_of_eq
        refine sum_eq_zero fun l _ => ?_
        simp only [hrefPrices]
        rw [if_neg (fun hh => hc hh.1), mul_zero]
    calc _ ≤ ∑ gk ∈ domain q i, (if gk.2.2 = col then ∑ l ∈ range 129,
            (cellF q R caps col i (h - min i 7) gk.1 gk.2.1 l : ℚ) /
              ((91 * 26 ^ i * SCALE : ℕ) : ℚ) else 0) := sum_le_sum term
      _ ≤ ∑ gk ∈ range 34 ×ˢ range 3 ×ˢ range 21, (if gk.2.2 = col then ∑ l ∈ range 129,
            (cellF q R caps col i (h - min i 7) gk.1 gk.2.1 l : ℚ) /
              ((91 * 26 ^ i * SCALE : ℕ) : ℚ) else 0) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro gk hg
            unfold domain at hg
            have := (mem_filter.mp hg).1
            simp only [mem_product, mem_Icc, mem_range] at this ⊢
            omega
          · intro _ _ _
            split
            · exact sum_nonneg fun _ _ => Fnn _ _ _
            · exact le_rfl
      _ ≤ ∑ M ∈ range 34, ∑ e ∈ range 3, ∑ l ∈ range 129,
            (cellF q R caps col i (h - min i 7) M e l : ℚ) / ((91 * 26 ^ i * SCALE : ℕ) : ℚ) := by
          rw [sum_product]
          refine sum_le_sum fun M _ => ?_
          rw [sum_product]
          refine sum_le_sum fun e _ => ?_
          dsimp only
          rw [Finset.sum_ite_eq']
          split
          · exact le_rfl
          · exact sum_nonneg fun _ _ => Fnn _ _ _
      _ = _ := by
          rw [partial_eq]
          push_cast
          simp only [sum_div]
  · exact le_of_eq (sum_eq_zero fun gk _ => sum_eq_zero fun l _ => by
      simp only [hrefPrices]
      rw [if_neg (fun hh => by omega), mul_zero])

/-- `M6`: the column bill is at most `HRef / SCALE`. -/
theorem hrefPrices_bill_le (hq : q ≤ 28) :
    ∑ i ∈ range (q + 1), (hrefPrices q R caps col h i).bill ≤
      (Uniform2752InteriorBandSieveUpperRef.HRef q R caps h col : ℚ) / (SCALE : ℚ) := by
  have sp : (0 : ℚ) < SCALE := by exact_mod_cast scale_pos
  unfold Prices.bill
  rw [sum_add_distrib]
  unfold Uniform2752InteriorBandSieveUpperRef.HRef Uniform2752InteriorBandSieveUpperRef.mainH
  rw [show 1 + min q 33 = q + 1 by omega, list_sum_range, list_sum_range, Nat.cast_add, add_div]
  refine (add_le_add ?_ ?_).trans_eq (add_comm _ _)
  · rw [Nat.cast_sum, sum_div]
    calc _ ≤ ∑ i ∈ range (q + 1), (if i < Uniform2752InteriorBandSieveShortRef.MAXM + 1 then
            (ceildiv (extraRef q R caps i h col) (Uniform2752InteriorBandSieveBinsRef.FAR *
              Uniform2752InteriorBandSieveBinsRef.NEAR * T ^ i) : ℚ) / SCALE else 0) := by
          refine sum_le_sum fun i _ => ?_
          split
          · rw [short_eq]
            exact round_le _ _
          · rename_i hi
            rw [keys_empty (by omega), sum_empty]
      _ = ∑ i ∈ (range (q + 1)).filter (· < Uniform2752InteriorBandSieveShortRef.MAXM + 1),
            (ceildiv (extraRef q R caps i h col) (Uniform2752InteriorBandSieveBinsRef.FAR *
              Uniform2752InteriorBandSieveBinsRef.NEAR * T ^ i) : ℚ) / SCALE := (sum_filter _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => by positivity)
  · rw [Nat.cast_sum, sum_div]
    refine sum_le_sum fun i _ => (long_le q R caps col h hq i).trans ?_
    by_cases hm : min i 7 ≤ h
    · rw [if_pos hm]
      have hm' : min i CUT ≤ h := by unfold CUT; exact hm
      rw [if_pos hm']
      exact round_le _ _
    · rw [if_neg hm]
      positivity

end
end

#print axioms small_toNat_eq
#print axioms small_spec
#print axioms levels_bound
#print axioms hrefPrices_pay
#print axioms hrefPrices_bill_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
