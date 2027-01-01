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
  the peak `levelsTop` stops at. -/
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

end
end

#print axioms small_toNat_eq
#print axioms small_spec
#print axioms levels_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
