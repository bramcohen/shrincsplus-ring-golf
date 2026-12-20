import Uniform2753OpenJoin
import Uniform2753SidesData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Forward proofs for both sides of `SidePair g` from passing row checks.

For `1 ≤ r ≤ 2047` exactly one allowed tile of `Forest.sides` ends at `r`, namely `tile r`. Exactly
one allowed tile of the flipped band ends at `r`, namely `flipTile r`, its reflection. Both have left
end `lft r` and weight `wNum g r / wDen r`. So the Forward step for each side is the single-tile
inequality `Spec.step`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
namespace SheetMass
open Arrival
namespace Sides

/-- All allowed tiles. -/
def tiles : Finset Tile :=
  (range 11).biUnion fun i => (Icc (0:ℤ) (2^i)).image fun x => (i, x)

theorem mem_tiles (z : Tile) : z ∈ tiles ↔ z.1 < 11 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2^z.1 := by
  obtain ⟨i, x⟩ := z
  simp only [tiles, mem_biUnion, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, y, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨hj, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨i, h1, x, ⟨h2, h3⟩, rfl, rfl⟩

def tile (r : ℕ) : Tile := (level r, (pos r : ℤ))
def flipTile (r : ℕ) : Tile := (level r, (2 ^ level r : ℤ) - pos r)

theorem facts : ∀ r, 1 ≤ r → r ≤ 2047 →
    level r ≤ 10 ∧ unit r = 2 ^ (10 - level r) ∧ r = (2 * pos r + 1) * unit r ∧
      pos r < 2 ^ level r := by
  have h : (List.range' 1 2047).all (fun r => decide (level r ≤ 10 ∧
      unit r = 2 ^ (10 - level r) ∧ r = (2 * pos r + 1) * unit r ∧ pos r < 2 ^ level r)) = true := by
    decide +kernel
  intro r h1 h2
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range'_1.mpr ⟨h1, by omega⟩))

theorem oddPow {x y a b : ℕ} (h : (2*x+1) * 2^a = (2*y+1) * 2^b) : a = b ∧ x = y := by
  wlog hab : a ≤ b generalizing x y a b
  · obtain ⟨h1, h2⟩ := this h.symm (by omega); exact ⟨h1.symm, h2.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h' : 2*x+1 = (2*y+1) * 2^d := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos a)
    rw [h, pow_add]; ring
  rcases d with _ | d
  · simp at h'; omega
  · have := congrArg (· % 2) h'
    simp [Nat.add_mod, Nat.mul_mod, pow_succ] at this

theorem unitPos (r : ℕ) : 0 < unit r := by unfold unit; positivity

theorem sizeCast (n : ℕ) : size n = ((2 ^ n : ℕ) : ℤ) := by simp [size]

/-- The scaled tile identity `(2·pos+1)·unit = r` in ℤ, with `unit = 2^(10-level)`. -/
theorem castR {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    (2 * (pos r : ℤ) + 1) * size (11 - level r - 1) = r := by
  obtain ⟨_, hu, hr, _⟩ := facts r h1 h2
  rw [sizeCast, show 11 - level r - 1 = 10 - level r by omega, ← hu]
  exact_mod_cast hr.symm

theorem right_tile {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    Forest.sides.right (tile r) = r := by
  change Cover.R 11 (level r) (pos r) = r
  unfold Cover.R
  rw [castR h1 h2, sizeCast]
  norm_num
  omega

theorem left_tile {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    Forest.sides.left (tile r) = lft r := by
  change Cover.L 11 (level r) (pos r) = lft r
  have e := castR h1 h2
  unfold Cover.L lft
  have : (2 * (pos r : ℤ) - 1) * size (11 - level r - 1) = r - 2 * size (11 - level r - 1) := by
    linear_combination e
  rw [this, sizeCast, show 11 - level r - 1 = 10 - level r by omega,
    ← (facts r h1 h2).2.1]
  omega

theorem allowed_tile {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) : Forest.sides.allowed (tile r) := by
  obtain ⟨hl, _, _, hp⟩ := facts r h1 h2
  refine ⟨by change level r < 11; omega, by change (0:ℤ) ≤ pos r; omega, ?_⟩
  change (pos r : ℤ) ≤ size (level r)
  rw [sizeCast]; exact_mod_cast hp.le

/-- Odd-times-power form of an allowed tile's scaled endpoint. -/
theorem toOdd {i : ℕ} {x : ℤ} (hi : i < 11) (hx : 0 ≤ x) (n : ℕ)
    (h : (2 * x + 1) * size (11 - i - 1) = n) :
    (2 * x.toNat + 1) * 2 ^ (10 - i) = n := by
  rw [sizeCast, show 11 - i - 1 = 10 - i by omega] at h
  have : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  rw [← this] at h
  exact_mod_cast h

theorem only_tile {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (z : Tile)
    (ha : Forest.sides.allowed z) (hr : Forest.sides.right z = r) : z = tile r := by
  obtain ⟨i, x⟩ := z
  obtain ⟨hi, hx, _⟩ := ha
  change i < 11 at hi
  change 0 ≤ x at hx
  change Cover.R 11 i x = r at hr
  unfold Cover.R at hr
  obtain ⟨hl, hu, hrr, _⟩ := facts r h1 h2
  have big : (2 * x + 1) * size (11 - i - 1) = r := by
    simp only [sizeCast] at hr ⊢
    push_cast at hr ⊢
    omega
  have e := toOdd hi hx r big
  rw [hrr, hu] at e
  obtain ⟨ea, ex⟩ := oddPow e
  simp only [tile, Prod.mk.injEq]
  constructor
  · omega
  · rw [← ex]; exact (Int.toNat_of_nonneg hx).symm

theorem tiles_right {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    tiles.filter (fun z => Forest.sides.right z = r) = {tile r} := by
  ext z
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hz, hr⟩
    exact only_tile h1 h2 z ((mem_tiles z).mp hz) hr
  · rintro rfl
    exact ⟨(mem_tiles _).mpr (allowed_tile h1 h2), right_tile h1 h2⟩

theorem levelPow {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) : 2 ^ level r * unit r = 1024 := by
  obtain ⟨hl, hu, _, _⟩ := facts r h1 h2
  rw [hu, ← pow_add, show level r + (10 - level r) = 10 by omega]; norm_num

theorem allowed_flip {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    (Forest.sides.flip 2048).allowed (flipTile r) := by
  obtain ⟨hl, _, _, hp⟩ := facts r h1 h2
  refine ⟨by change level r < 11; omega, ?_, ?_⟩
  · change (0:ℤ) ≤ 2 ^ level r - pos r
    have : (pos r : ℤ) < (2 ^ level r : ℕ) := by exact_mod_cast hp
    push_cast at this; omega
  · change (2 ^ level r : ℤ) - pos r ≤ size (level r)
    rw [sizeCast]; push_cast; omega

/-- `(2·pos+1)·unit = r` and `2^level·unit = 1024` in ℤ. -/
theorem intFacts {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    (2 * (pos r : ℤ) + 1) * unit r = r ∧ (2 ^ level r : ℤ) * unit r = 1024 := by
  obtain ⟨_, _, hr, _⟩ := facts r h1 h2
  exact ⟨by exact_mod_cast hr.symm, by exact_mod_cast levelPow h1 h2⟩

theorem sizeUnit {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) : size (11 - level r - 1) = unit r := by
  rw [sizeCast, show 11 - level r - 1 = 10 - level r by omega, ← (facts r h1 h2).2.1]

theorem right_flip {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    (Forest.sides.flip 2048).right (flipTile r) = r := by
  change 2048 - Cover.L 11 (level r) ((2 ^ level r : ℤ) - pos r) = r
  obtain ⟨e, lp⟩ := intFacts h1 h2
  unfold Cover.L
  rw [sizeUnit h1 h2]
  have : (2 * ((2 ^ level r : ℤ) - pos r) - 1) * unit r = 2048 - r := by
    linear_combination 2 * lp - e
  rw [this]; omega

theorem left_flip {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    (Forest.sides.flip 2048).left (flipTile r) = lft r := by
  change 2048 - Cover.R 11 (level r) ((2 ^ level r : ℤ) - pos r) = lft r
  obtain ⟨e, lp⟩ := intFacts h1 h2
  unfold Cover.R lft
  rw [sizeUnit h1 h2, sizeCast]
  have : (2 * ((2 ^ level r : ℤ) - pos r) + 1) * unit r = 2048 - r + 2 * unit r := by
    linear_combination 2 * lp - e
  rw [this]; norm_num; omega

theorem only_flip {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (z : Tile)
    (ha : (Forest.sides.flip 2048).allowed z) (hr : (Forest.sides.flip 2048).right z = r) :
    z = flipTile r := by
  obtain ⟨i, x⟩ := z
  obtain ⟨hi, hx, _⟩ := ha
  change i < 11 at hi
  change 0 ≤ x at hx
  change 2048 - Cover.L 11 i x = r at hr
  unfold Cover.L at hr
  obtain ⟨hl, hu, hrr, hp⟩ := facts r h1 h2
  have pos2 : (2:ℤ) ^ (11 - i - 1) > 0 := by positivity
  rw [sizeCast] at hr
  push_cast at hr
  have big : (2 * x - 1) * 2 ^ (11 - i - 1) = (2048 - r : ℤ) := by
    have := le_max_left (0:ℤ) ((2 * x - 1) * 2 ^ (11 - i - 1)); omega
  have x1 : 1 ≤ x := by
    by_contra c
    have : (2 * x - 1) * (2:ℤ) ^ (11 - i - 1) < 0 := mul_neg_of_neg_of_pos (by omega) pos2
    omega
  have odd : (2 * (x - 1) + 1) * size (11 - i - 1) = ((2048 - r : ℕ) : ℤ) := by
    rw [sizeCast]; push_cast; rw [Nat.cast_sub (by omega)]; push_cast; linear_combination big
  have e1 := toOdd hi (by omega) _ odd
  obtain ⟨e, lp⟩ := intFacts h1 h2
  have e2 : (2 * (2 ^ level r - pos r - 1) + 1) * 2 ^ (10 - level r) = 2048 - r := by
    rw [← hu]
    have : (((2 * (2 ^ level r - pos r - 1) + 1) * unit r : ℕ) : ℤ) = ((2048 - r : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ level r - pos r),
        Nat.cast_sub (by omega : pos r ≤ 2 ^ level r), Nat.cast_sub (by omega : r ≤ 2048)]
      linear_combination 2 * lp - e
    exact_mod_cast this
  rw [← e2] at e1
  obtain ⟨ea, ex⟩ := oddPow e1
  simp only [flipTile, Prod.mk.injEq]
  have ht : ((x - 1).toNat : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
  have ex' : ((x - 1).toNat : ℤ) = ((2 ^ level r - pos r - 1 : ℕ) : ℤ) := by rw [ex]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ level r - pos r),
    Nat.cast_sub (by omega : pos r ≤ 2 ^ level r)] at ex'
  constructor
  · omega
  · omega

theorem tiles_flip {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    tiles.filter (fun z => (Forest.sides.flip 2048).right z = r) = {flipTile r} := by
  ext z
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hz, hr⟩
    exact only_flip h1 h2 z ((mem_tiles z).mp hz) hr
  · rintro rfl
    exact ⟨(mem_tiles _).mpr (allowed_flip h1 h2), right_flip h1 h2⟩

/-! Weights. -/

theorem rate {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (g : ℕ) (z : Tile) (hz : z.1 = level r) :
    tileRate (3*g+2) z = (rateNum g r : ℚ) / (2 * unit r) := by
  obtain ⟨hl, hu, _, _⟩ := facts r h1 h2
  have up : (0:ℚ) < unit r := by exact_mod_cast unitPos r
  have h2u : (2:ℚ) ^ (11 - z.1) = 2 * unit r := by
    rw [hz, show 11 - level r = (10 - level r) + 1 by omega, pow_succ, hu]; push_cast; ring
  unfold tileRate rateNum
  rw [h2u, mul_one_div, ← div_self (show (2 * (unit r : ℚ)) ≠ 0 by positivity),
    min_div_div_right (by positivity)]
  push_cast
  field_simp

/-- The archived numerator uses 48, so it also pays the sharper edge factor with 24. -/
theorem edgeVal {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (z : Tile) (hz : z.1 = level r)
    (hc : (z.1 < 10 ∧ (z.2 = 0 ∨ z.2 = size z.1)) ↔ (level r < 10 ∧ pos r = 0)) :
    GapEdges.edge z ≤ (edgeNum r : ℚ) / unit r := by
  obtain ⟨hl, hu, _, _⟩ := facts r h1 h2
  have up : (0:ℚ) < unit r := by exact_mod_cast unitPos r
  unfold GapEdges.edge edgeNum
  by_cases c : level r < 10 ∧ pos r = 0
  · rw [if_pos (hc.mpr c), if_pos c, GapEdges.span, hz]
    rw [sizeCast, ← hu, Int.cast_natCast, ← div_self up.ne', max_div_div_right up.le]
    apply div_le_div_of_nonneg_right _ up.le
    push_cast
    exact max_le_max le_rfl (by norm_num)
  · rw [if_neg (fun h => c (hc.mp h)), if_neg c, div_self up.ne']

theorem aliasVal {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (z : Tile) (hz : z.1 = level r)
    (hd : level r = 10 → GapEdges.dist z.2 = (dist (pos r) : ℤ)) :
    GapEdges.aliasFee z = if aliasDiv r = 0 then 0 else 1 / (aliasDiv r : ℚ) := by
  unfold GapEdges.aliasFee GapEdges.raw aliasDiv
  by_cases c : level r = 10 ∧ dist (pos r) < 512
  · have d := hd c.1
    rw [if_pos (by rw [hz, d]; exact ⟨c.1, by exact_mod_cast c.2⟩), if_pos c, d, Int.toNat_natCast]
    rw [if_neg (by positivity)]
    set e := 1 + Nat.log2 (2 * dist (pos r) + 1)
    rw [one_div_pow]
    rcases le_total 24 (2 ^ e) with h | h
    · rw [max_eq_right h, min_eq_left]
      · push_cast; rfl
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    · rw [max_eq_left h, min_eq_right]
      · norm_num
      · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  · rw [if_neg c, if_pos rfl]
    rw [if_neg]
    · norm_num
    · rintro ⟨a, b⟩
      apply c
      have a' : level r = 10 := hz ▸ a
      have d := hd a'
      rw [d] at b
      exact ⟨a', by exact_mod_cast b⟩

theorem weight {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (g : ℕ) (z : Tile) (hz : z.1 = level r)
    (hc : (z.1 < 10 ∧ (z.2 = 0 ∨ z.2 = size z.1)) ↔ (level r < 10 ∧ pos r = 0))
    (hd : level r = 10 → GapEdges.dist z.2 = (dist (pos r) : ℤ)) :
    wholeTile g (1/134) z ≤ (wNum g r : ℚ) / wDen g r := by
  have up : (0:ℚ) < unit r := by exact_mod_cast unitPos r
  unfold wholeTile returnTile freshTile
  rw [rate h1 h2 g z hz, aliasVal h1 h2 z hz hd]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (edgeVal h1 h2 z hz hc) (by positivity)) (by norm_num))) (le_of_eq ?_)
  unfold wNum wDen
  split_ifs with h0
  · push_cast; field_simp; ring
  · have : (0:ℚ) < aliasDiv r := by exact_mod_cast Nat.pos_of_ne_zero h0
    push_cast; field_simp

theorem wDenPos (g r : ℕ) : 0 < wDen g r := by
  have := unitPos r
  unfold wDen; split_ifs with h
  · positivity
  · exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero h)

theorem weight_le {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (g : ℕ) (z : Tile) (hz : z.1 = level r)
    (hc : (z.1 < 10 ∧ (z.2 = 0 ∨ z.2 = size z.1)) ↔ (level r < 10 ∧ pos r = 0))
    (hd : level r = 10 → GapEdges.dist z.2 = (dist (pos r) : ℤ)) :
    wholeTile g (1/134) z ≤ (wn g r : ℚ) / 2^M := by
  refine (weight h1 h2 g z hz hc hd).trans ?_
  have := Spec.roundUp (wNum g r * 2^M) (wDen g r) (wDenPos g r)
  rw [le_div_iff₀ (by positivity)]
  unfold wn
  push_cast at this ⊢
  calc (wNum g r : ℚ) / wDen g r * 2^M = (wNum g r * 2^M : ℚ) / wDen g r := by ring
    _ ≤ _ := this

theorem tileCond {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    ((tile r).1 < 10 ∧ ((tile r).2 = 0 ∨ (tile r).2 = size (tile r).1)) ↔
      (level r < 10 ∧ pos r = 0) := by
  obtain ⟨_, _, _, hp⟩ := facts r h1 h2
  simp only [tile, sizeCast]
  have : (pos r : ℤ) < (2 ^ level r : ℕ) := by exact_mod_cast hp
  constructor
  · rintro ⟨a, b | b⟩
    · exact ⟨a, by exact_mod_cast b⟩
    · omega
  · rintro ⟨a, b⟩; exact ⟨a, Or.inl (by rw [b]; rfl)⟩

theorem flipCond {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    ((flipTile r).1 < 10 ∧ ((flipTile r).2 = 0 ∨ (flipTile r).2 = size (flipTile r).1)) ↔
      (level r < 10 ∧ pos r = 0) := by
  obtain ⟨_, _, _, hp⟩ := facts r h1 h2
  simp only [flipTile, sizeCast]
  have : (pos r : ℤ) < (2 ^ level r : ℕ) := by exact_mod_cast hp
  push_cast at this ⊢
  constructor
  · rintro ⟨a, b | b⟩
    · omega
    · exact ⟨a, by omega⟩
  · rintro ⟨a, b⟩; exact ⟨a, Or.inr (by rw [b]; push_cast; ring)⟩

theorem tileDist {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (h : level r = 10) :
    GapEdges.dist (tile r).2 = (dist (pos r) : ℤ) := by
  obtain ⟨_, _, _, hp⟩ := facts r h1 h2
  rw [h] at hp
  simp only [tile, GapEdges.dist, dist]
  push_cast [Nat.cast_sub (by norm_num at hp; omega : pos r ≤ 1024)]
  rfl

theorem flipDist {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) (h : level r = 10) :
    GapEdges.dist (flipTile r).2 = (dist (pos r) : ℤ) := by
  obtain ⟨_, _, _, hp⟩ := facts r h1 h2
  rw [h] at hp
  simp only [flipTile, GapEdges.dist, dist, h]
  push_cast [Nat.cast_sub (by norm_num at hp; omega : pos r ≤ 1024)]
  norm_num
  omega

/-! Forward for both sides. -/

theorem spec_gap (g gap : ℕ) : (spec g gap).gap = gap := rfl
theorem spec_n (g gap : ℕ) : (spec g gap).n = wn g := rfl
theorem spec_lft (g gap : ℕ) : (spec g gap).lft = lft := rfl

theorem segNN (s : Spec) (t : Trie) (g r u l : ℤ) : 0 ≤ segment (s.A t) g r u l :=
  sum_nonneg fun i _ => s.nonneg t i l

theorem leftForward (g : ℕ) (hg : 1 ≤ g) (L : Trie) (h : (spec g (g-1)).Good L) :
    Forward Forest.sides tiles (g-1) 2047 (wholeTile g (1/134)) ((spec g (g-1)).A L) := by
  refine fromIntervals (fun z hz => (mem_tiles z).mpr hz) (wholeNN (by norm_num) g)
    (fun u => (spec g (g-1)).start L u) ?_
  intro r u hr hN
  set R := r.toNat with hR
  have h1 : 1 ≤ R := by omega
  have h2 : R ≤ 2047 := by omega
  have rr : r = (R : ℤ) := by omega
  rw [rr, tiles_right h1 h2, sum_singleton, left_tile h1 h2]
  have st := (spec g (g-1)).step L h (R : ℤ) (by omega) (by omega) u
  simp only [Int.toNat_natCast, spec_gap, spec_n, spec_lft] at st
  have gg : (((g - 1 : ℕ) : ℤ)) = (g : ℤ) - 1 := by omega
  rw [gg] at st
  refine le_trans (mul_le_mul_of_nonneg_right
    (weight_le h1 h2 g (tile R) rfl (tileCond h1 h2) (tileDist h1 h2)) (segNN _ _ _ _ _ _)) ?_
  unfold Arrival.segment
  exact st

theorem rightForward (g : ℕ) (R0 : Trie) (h : (spec g g).Good R0) :
    Forward (Forest.sides.flip 2048) tiles g 2047 (wholeTile g (1/134)) ((spec g g).A R0) := by
  refine fromIntervals (fun z hz => (mem_tiles z).mpr hz) (wholeNN (by norm_num) g)
    (fun u => (spec g g).start R0 u) ?_
  intro r u hr hN
  set R := r.toNat with hR
  have h1 : 1 ≤ R := by omega
  have h2 : R ≤ 2047 := by omega
  have rr : r = (R : ℤ) := by omega
  rw [rr, tiles_flip h1 h2, sum_singleton, left_flip h1 h2]
  have st := (spec g g).step R0 h (R : ℤ) (by omega) (by omega) u
  simp only [Int.toNat_natCast, spec_gap, spec_n, spec_lft] at st
  refine le_trans (mul_le_mul_of_nonneg_right
    (weight_le h1 h2 g (flipTile R) rfl (flipCond h1 h2) (flipDist h1 h2)) (segNN _ _ _ _ _ _)) ?_
  unfold Arrival.segment
  exact st

/-- A side pair from passing row checks. -/
def pairOf (g : ℕ) (hg : 1 ≤ g) (L R0 : Trie) (hL : (spec g (g-1)).Good L)
    (hR : (spec g g).Good R0) : SidePair g :=
  ⟨tiles, tiles, (spec g (g-1)).A L, (spec g g).A R0, leftForward g hg L hL, rightForward g R0 hR⟩

#print axioms leftForward
#print axioms rightForward

end Sides
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
