import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Lean.ToExpr

/-! Rounded side recurrences for `SidePair`.

A side is a single-tile recurrence on right endpoints `r = 1 … 2047`. Row `r` lists the prefix sums
`S r c = ∑ i ∈ [a r, c), val i (a r)` for `c = a r + 1 … r`, where `val i c = ⌈n i · S i c / 2^M⌉`
scaled by `2^K`. The rows are data in a trie keyed by `r`. `Good`, checked in row slices by
`sliceOK`, re-verifies every entry, and `step` turns `Good` into the Forward step inequality
for the rational function `A`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
open Finset

/-- Scale of stored values and of rounded weights. -/
def K : ℕ := 160
def M : ℕ := 64

/-- Fixed-depth binary trie of rows. -/
inductive Trie where
  | nil : Trie
  | leaf (v : List ℕ) : Trie
  | node (l r : Trie) : Trie
deriving Inhabited, Lean.ToExpr

def Trie.find : ℕ → Trie → ℕ → List ℕ
  | 0, .leaf v, _ => v
  | 0, _, _ => []
  | _+1, .nil, _ => []
  | _+1, .leaf _, _ => []
  | d+1, .node l r, k => if k % 2 = 0 then find d l (k / 2) else find d r (k / 2)

def Trie.row (t : Trie) (r : ℕ) : List ℕ := t.find 11 r

def Trie.insert : ℕ → Trie → ℕ → List ℕ → Trie
  | 0, _, _, v => .leaf v
  | d+1, .node l r, k, v =>
    if k % 2 = 0 then .node (insert d l (k / 2) v) r else .node l (insert d r (k / 2) v)
  | d+1, _, k, v =>
    if k % 2 = 0 then .node (insert d .nil (k / 2) v) .nil else .node .nil (insert d .nil (k / 2) v)

/-- One side: gap, rounded weight numerators over `2^M`, left endpoint of the tile ending at `r`. -/
structure Spec where
  gap : ℕ
  n : ℕ → ℕ
  lft : ℕ → ℕ

namespace Spec
variable (s : Spec) (t : Trie)

def a (r : ℕ) : ℕ := s.lft r - s.gap

/-- Stored prefix of row `r` at cut `c`; zero up to the row start. -/
def S (r c : ℕ) : ℕ := if c ≤ s.a r then 0 else (t.row r).getD (c - s.a r - 1) 0

/-- Value of row `i` at cut `c`, scaled by `2^K`. Row zero is the unit start. -/
def val (i c : ℕ) : ℕ :=
  if i = 0 then 2^K else if c ≤ s.a i then 0 else (s.n i * s.S t i c + (2^M - 1)) / 2^M

/-- Walk row `r` from cut `i` with previous prefix `prev`. -/
def rowOK (r : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], i, _ => i == r
  | x :: xs, i, prev => x == prev + s.val t i (s.a r) && rowOK r xs (i+1) x

/-- Rows `lo ≤ r < hi` pass. -/
def sliceOK (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun r => s.rowOK t r (t.row r) (s.a r) 0

/-- Every row `1 ≤ r ≤ 2047` passes. -/
def Good : Prop := ∀ r, 1 ≤ r → r ≤ 2047 → s.rowOK t r (t.row r) (s.a r) 0 = true

theorem sliceRow {lo hi r : ℕ} (h : s.sliceOK t lo hi = true) (h1 : lo ≤ r) (h2 : r < hi) :
    s.rowOK t r (t.row r) (s.a r) 0 = true :=
  List.all_eq_true.mp h r (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-- The rational side function. -/
def A (r u : ℤ) : ℚ :=
  if r ≤ 0 then 1 else (s.val t r.toNat (min r.toNat (u - s.gap).toNat) : ℚ) / 2^K

theorem walk (r : ℕ) : ∀ (L : List ℕ) (i prev : ℕ), s.rowOK t r L i prev = true →
    i + L.length = r ∧ ∀ j < L.length,
      L.getD j 0 = (if j = 0 then prev else L.getD (j-1) 0) + s.val t (i+j) (s.a r) := by
  intro L
  induction L with
  | nil => intro i prev h; simp [rowOK] at h; simp [h]
  | cons x xs ih =>
    intro i prev h
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hr⟩ := h
    obtain ⟨len, cells⟩ := ih (i+1) x hr
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro j hj
    rcases j with _ | j
    · simpa using hx
    · have c := cells j (by simp only [List.length_cons] at hj; omega)
      rw [show i + (j+1) = i + 1 + j by omega]
      simp only [List.getD_cons_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [c]
      rcases j with _ | j
      · simp
      · simp

theorem prefixSum (h : s.Good t) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2047) :
    ∀ c, c ≤ r → s.S t r c = ∑ i ∈ Ico (s.a r) c, s.val t i (s.a r) := by
  have ok := h r h1 h2
  obtain ⟨len, cells⟩ := s.walk t r _ _ _ ok
  intro c
  induction c with
  | zero => intro _; simp [S]
  | succ c ih =>
    intro hc
    by_cases lo : c + 1 ≤ s.a r
    · rw [S, if_pos lo, Ico_eq_empty (by omega), sum_empty]
    have ac : s.a r ≤ c := by omega
    rw [sum_Ico_succ_top ac, ← ih (by omega)]
    have cell := cells (c - s.a r) (by omega)
    rw [S, if_neg lo, show c + 1 - s.a r - 1 = c - s.a r by omega, cell,
      show s.a r + (c - s.a r) = c by omega]
    congr 1
    by_cases z : c - s.a r = 0
    · rw [if_pos z, S, if_pos (by omega)]
    · rw [if_neg z, S, if_neg (by omega), show c - s.a r - 1 = c - s.a r - 1 by rfl]

theorem roundUp (x m : ℕ) (hm : 0 < m) : (x : ℚ) / m ≤ ((x + (m - 1)) / m : ℕ) := by
  have h := Nat.lt_div_mul_add (a := x + (m - 1)) hm
  have h' : x ≤ (x + (m - 1)) / m * m := by omega
  rw [div_le_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast h'

theorem castIco (a b : ℕ) (f : ℤ → ℚ) :
    ∑ i ∈ Ico (a : ℤ) b, f i = ∑ i ∈ Ico a b, f i := by
  have e : Ico (a : ℤ) b = (Ico a b).map Nat.castEmbedding := by
    ext x
    simp only [mem_map, mem_Ico, Nat.castEmbedding_apply]
    constructor
    · intro h; exact ⟨x.toNat, by omega, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [e, sum_map]
  rfl

theorem nonneg (r u : ℤ) : 0 ≤ s.A t r u := by
  unfold A; split <;> positivity

theorem start (u : ℤ) : 1 ≤ s.A t 0 u := by simp [A]

/-- The step inequality for one side with weight numerator `n r` over `2^M`. -/
theorem step (h : s.Good t) (r : ℤ) (h1 : 0 < r) (h2 : r ≤ 2047) (u : ℤ) :
    ((s.n r.toNat : ℚ) / 2^M) *
        ∑ i ∈ Ico (max 0 ((s.lft r.toNat : ℤ) - s.gap)) (min r (u - s.gap)),
          s.A t i (s.lft r.toNat) ≤ s.A t r u := by
  set R := r.toNat with hR
  have rR : r = R := by omega
  set a := s.a R with ha
  have lo : max 0 ((s.lft R : ℤ) - s.gap) = (a : ℤ) := by
    simp only [a, Spec.a]; omega
  rw [lo]
  by_cases e : min r (u - s.gap) ≤ a
  · rw [Ico_eq_empty (by omega), sum_empty, mul_zero]
    exact s.nonneg t r u
  set σ := min R (u - s.gap).toNat with hσ
  have top : min r (u - s.gap) = (σ : ℤ) := by simp only [hσ]; omega
  rw [top, castIco]
  have each : ∀ i ∈ Ico a σ, s.A t (i : ℤ) (s.lft R) = (s.val t i a : ℚ) / 2^K := by
    intro i hi
    rw [mem_Ico] at hi
    unfold A
    by_cases z : (i : ℤ) ≤ 0
    · have : i = 0 := by omega
      subst this
      rw [if_pos z, val, if_pos rfl]
      simp
    rw [if_neg z]
    congr 3
    simp only [Int.toNat_natCast, a, Spec.a] at hi ⊢
    omega
  rw [sum_congr rfl each, ← sum_div, ← Nat.cast_sum,
    ← s.prefixSum t h (by omega) (by omega) σ (by omega)]
  unfold A
  rw [if_neg (by omega), ← hR, ← hσ]
  have big : ¬ σ ≤ a := by omega
  rw [val, if_neg (by omega), if_neg big]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have := roundUp (s.n R * s.S t R σ) (2^M) (by positivity)
  push_cast at this ⊢
  rw [div_mul_eq_mul_div]
  exact this

end Spec

/-- Rows of one side, computed for `eval%`. Not trusted: `sliceOK` verifies them. -/
def Spec.rows (s : Spec) : Trie := Id.run do
  let mut last : Array (List ℕ) := Array.replicate 2048 []
  let mut t : Trie := .nil
  for r in [1:2048] do
    let a := s.a r
    let mut acc := 0
    let mut out : Array ℕ := #[]
    for i in [a:r] do
      let v :=
        if i = 0 then 2^K
        else if a ≤ s.a i then 0
        else (s.n i * (last[i]!).getD (a - s.a i - 1) 0 + (2^M - 1)) / 2^M
      acc := acc + v
      out := out.push acc
    last := last.set! r out.toList
    t := t.insert 11 r out.toList
  return t

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
