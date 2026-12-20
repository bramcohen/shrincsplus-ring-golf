import Uniform2754IncompleteSolve
import Uniform2754IncompletePoly2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Cast.Field
/-!
The kernel evaluator of `solve`, the recursion over width classes of the slot polynomials of the
Incomplete suffix (judeallred-f1, CH40b).

`IncompleteSlots.solve` picks, at each node `(classes, demand v, names L)`, one of three upper
bounds by a score in exact rationals, and returns the polynomial and the score.  This file computes
both in natural numbers, exactly, one node at a time from the values of its children:

* the score over the common denominator `Dn L = K^(L+1) L! Lv`, where `K = 1000 * 2048` clears the
  selection values and `Lv` is a common multiple of the demands at which the fractional rule is
  chosen (`term_eq`, `score_unit`);
* the polynomial through natural coefficients `A j l e` with `coefficient = A / sig L l`, where
  `sig L l = L! 2^(11 l) Lv` (`Coefs`), packed in `Λ` at a point `X` (`Packs`, tables of
  `IncompletePoly2`), together with one number bounding every coefficient, which lets the tables of
  the roots be decoded when it is below `X`.  At a node of the full enumeration a class taking `m` names multiplies the
  packed table of its child by `C(L, m) (n + r x)^m` (`termP2`, `full_packs`, from
  `IncompletePoly2.cauchy`); the fractional rule needs `v ∣ L! Lv`.

`nodeVal` is the computation of one node from a lookup `child` of the next class level, and
`nodeVal_rep` its correctness: if every entry the lookup returns represents the next level
(`Rep`), the computed entry represents the node, its score exactly and, when asked for, its
polynomial exactly.  Nothing is rounded.  The polynomial is only computed where it is asked for
(`want`), since most nodes are only needed for their scores.
-/
namespace Uniform2754.IncompleteSolveEval

open Finset IncompleteSlots IncompletePoly2 IncompleteWordEval

/-- The common denominator of the selection values: `1000 * 2048`. -/
def K : ℕ := 2048000

/-- Parameters: the penalty, a common multiple `Lv` of the demands, and the packing point `X`. -/
structure Par where
  pen : ℕ
  Lv : ℕ
  X : ℕ

/-- The denominator of the scores at `L` names. -/
def Dn (pp : Par) (L : ℕ) : ℕ := K ^ (L + 1) * L.factorial * pp.Lv

/-- The scale of the coefficients with `l` reused names at `L` names. -/
def sig (pp : Par) (L l : ℕ) : ℕ := L.factorial * 2 ^ (11 * l) * pp.Lv

theorem Dn_pos (pp : Par) (h : 0 < pp.Lv) (L : ℕ) : 0 < Dn pp L := by
  unfold Dn K
  positivity

theorem sig_pos (pp : Par) (h : 0 < pp.Lv) (L l : ℕ) : 0 < sig pp L l := by
  unfold sig
  positivity

/-- A computed node: the score numerator and, where asked for, the table at `X` and a bound on
the coefficients. -/
structure Entry where
  N : ℕ
  U : Option (P2 × ℕ)
deriving DecidableEq, Lean.ToExpr

/-- The polynomial of a node through natural coefficients, zero beyond `L` reused names. -/
def Coefs (pp : Par) (Q : SPoly) (L : ℕ) (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ j l e, Q j l e = (A j l e : ℚ≥0) / sig pp L l) ∧ ∀ j l e, L < l → A j l e = 0

/-- A table holds the coefficients packed at `x`. -/
def Packs (L : ℕ) (A : ℕ → ℕ → ℕ → ℕ) (x : ℕ) (P : P2) : Prop :=
  ∀ j e, look P j e = ∑ l ∈ range (L + 1), A j l e * x ^ l

/-- An entry represents `solve` at a node: the score exactly over `Dn`, and the polynomial through
natural coefficients, packed at `X` and bounded by `M`. -/
def Rep (pp : Par) (ws : List Weight) (v : ℤ) (L : ℕ) (x : Entry) : Prop :=
  (solve pp.pen ws v L).2 = (x.N : ℚ≥0) / Dn pp L
    ∧ ∀ P M, x.U = some (P, M) → ∃ A, Coefs pp (solve pp.pen ws v L).1 L A ∧ Packs L A pp.X P
      ∧ ∀ j l e, A j l e ≤ M

/-- The table of the constant `c`. -/
def one2 (c : ℕ) : P2 := [[c]]

theorem look_one2 (c j e : ℕ) : look (one2 c) j e = if j = 0 ∧ e = 0 then c else 0 := by
  unfold look one2
  rcases j with _ | j <;> rcases e with _ | e <;> simp

theorem packs_one (pp : Par) (L x : ℕ) :
    Packs L (fun j l e => if j = 0 ∧ l = 0 ∧ e = 0 then sig pp L 0 else 0) x (one2 (sig pp L 0)) := by
  intro j e
  dsimp only
  rw [look_one2, sum_eq_single 0]
  · by_cases h : j = 0 ∧ e = 0
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), zero_mul]
  · intro l _ hl
    rw [if_neg (fun h' => hl h'.2.1), zero_mul]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos L)) h

theorem rep_one (pp : Par) (hL : 0 < pp.Lv) (ws : List Weight) (v : ℤ) (hv : v ≤ 0) (L : ℕ) :
    Rep pp ws v L ⟨Dn pp L, some (one2 (sig pp L 0), sig pp L 0)⟩ := by
  have hs : solve pp.pen ws v L = (sone, 1) := by cases ws <;> simp [solve, hv]
  have hD : (Dn pp L : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Dn_pos pp hL L).ne'
  have hS : (sig pp L 0 : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (sig_pos pp hL L 0).ne'
  refine ⟨by rw [hs, div_self hD], fun P M hU => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hU
  obtain ⟨rfl, rfl⟩ := hU
  refine ⟨_, ⟨fun j l e => ?_, fun j l e hl => ?_⟩, packs_one pp L _, fun j l e => ?_⟩
  · rw [hs]
    simp only [sone]
    split_ifs with h
    · obtain ⟨-, rfl, -⟩ := h
      exact (div_self hS).symm
    · simp
  · rw [if_neg (fun h => by omega)]
  · by_cases h : j = 0 ∧ l = 0 ∧ e = 0 <;> simp [h]

/-- The entry of a node without polynomial weight: no class left, or not enough width. -/
def zeroE (want : Bool) : Entry := ⟨0, if want then some ([], 0) else none⟩

theorem rep_zero (pp : Par) (ws : List Weight) (v : ℤ) (L : ℕ) (want : Bool)
    (hs : solve pp.pen ws v L = (szero, 0)) : Rep pp ws v L (zeroE want) := by
  refine ⟨by rw [hs]; simp [zeroE], fun P M hU => ?_⟩
  cases want <;> simp only [zeroE, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at hU
  obtain ⟨rfl, rfl⟩ := hU
  refine ⟨fun _ _ _ => 0, ⟨fun j l e => ?_, fun _ _ _ _ => rfl⟩, fun j e => ?_, fun _ _ _ => le_rfl⟩
  · rw [hs]; simp [szero]
  · simp [look_nil]

/-! ### The children of a node -/

/-- The child `m` of a node `(v, L)` of width `w`: granted when its demand is met, looked up
otherwise. -/
def childAt (pp : Par) (child : ℕ → ℕ → Option Entry) (w v L m : ℕ) : Option Entry :=
  if v ≤ w * m then some ⟨Dn pp (L - m), some (one2 (sig pp (L - m) 0), sig pp (L - m) 0)⟩
  else child (v - w * m) (L - m)
theorem childAt_rep (pp : Par) (hL : 0 < pp.Lv) (rest : List Weight) (child : ℕ → ℕ → Option Entry)
    (hchild : ∀ v L x, 0 < v → child v L = some x → Rep pp rest v L x) (w v L m : ℕ) (x : Entry)
    (h : childAt pp child w v L m = some x) : Rep pp rest ((v : ℤ) - w * m) (L - m) x := by
  unfold childAt at h
  split_ifs at h with hc
  · cases h
    refine rep_one pp hL rest _ ?_ _
    have : (v : ℤ) ≤ ((w * m : ℕ) : ℤ) := by exact_mod_cast hc
    push_cast at this
    linarith
  · have := hchild (v - w * m) (L - m) x (by omega) h
    rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this

/-- The values `f k, …, f (k + n - 1)`, if all are defined. -/
def optRange (f : ℕ → Option Entry) : ℕ → ℕ → Option (List Entry)
  | 0, _ => some []
  | n + 1, k =>
    match f k with
    | none => none
    | some a => (optRange f n (k + 1)).map (a :: ·)

def dfl : Entry := ⟨0, none⟩

theorem optRange_spec (f : ℕ → Option Entry) (n k : ℕ) (ks : List Entry) (h : optRange f n k = some ks) :
    ks.length = n ∧ ∀ i < n, f (k + i) = some (ks.getD i dfl) := by
  induction n generalizing k ks with
  | zero =>
    simp only [optRange, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    simp only [optRange] at h
    cases hf : f k with
    | none => rw [hf] at h; cases h
    | some a =>
      rw [hf] at h
      cases hr : optRange f n (k + 1) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := ih (k + 1) r hr
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hf
        | succ i =>
          rw [List.getD_cons_succ, ← h2 i (by omega)]
          congr 1
          omega

/-- The polynomial tables of a list of entries, if all are present. -/
def optUs : List Entry → Option (List (P2 × ℕ))
  | [] => some []
  | x :: xs =>
    match x.U with
    | none => none
    | some U => (optUs xs).map (U :: ·)

theorem optUs_spec (xs : List Entry) (Us : List (P2 × ℕ)) (h : optUs xs = some Us) :
    Us.length = xs.length ∧ ∀ i < xs.length, (xs.getD i dfl).U = some (Us.getD i ([], 0)) := by
  induction xs generalizing Us with
  | nil =>
    simp only [optUs, Option.some.injEq] at h
    subst h
    simp
  | cons x xs ih =>
    simp only [optUs] at h
    cases hx : x.U with
    | none => rw [hx] at h; cases h
    | some U =>
      rw [hx] at h
      cases hr : optUs xs with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := ih r hr
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ i => simpa using h2 i (by simpa using hi)

/-! ### Scores -/

/-- `C(n, k)` by falling factorials, which the kernel evaluates without the Pascal recursion. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The selection value of a class times `K`. -/
def Vc (pen : ℕ) (wt : Weight) : ℕ := wt.n * (if wt.e then 11 else 17) * 2048 + wt.r * pen * 1000

/-- The numerator of the score of the full enumeration over `Dn L`. -/
def nfAux (V L : ℕ) : ℕ → List Entry → ℕ
  | _, [] => 0
  | m, x :: xs => x.N * V ^ m * ch L m + nfAux V L (m + 1) xs

theorem nfAux_eq (V L k : ℕ) (xs : List Entry) :
    nfAux V L k xs = ∑ i ∈ range xs.length, (xs.getD i dfl).N * V ^ (k + i) * ch L (k + i) := by
  induction xs generalizing k with
  | nil => simp [nfAux]
  | cons x xs ih =>
    rw [nfAux, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]

theorem value_eq (pen : ℕ) (wt : Weight) :
    ((wt.n : ℚ≥0) * (if wt.e = true then 11 / 1000 else 17 / 1000) + (wt.r : ℚ≥0) / 2048 * (pen : ℚ≥0))
      = (Vc pen wt : ℚ≥0) / K := by
  apply NNRat.coe_injective
  unfold Vc K
  split_ifs <;> push_cast <;> ring

theorem Dn_split (pp : Par) (L m : ℕ) (h : m ≤ L) :
    Dn pp L = Dn pp (L - m) * K ^ m * m.factorial * L.choose m := by
  unfold Dn
  have h1 : L.factorial = L.choose m * m.factorial * (L - m).factorial :=
    (Nat.choose_mul_factorial_mul_factorial h).symm
  have h2 : K ^ (L + 1) = K ^ (L - m + 1) * K ^ m := by rw [← pow_add]; congr 1; omega
  rw [h1, h2]
  ring

/-- One term of the score of the full enumeration, over the denominator at `L`. -/
theorem term_eq (pp : Par) (hL : 0 < pp.Lv) (L m N V : ℕ) (h : m ≤ L) :
    (N : ℚ≥0) / Dn pp (L - m) * ((V : ℚ≥0) / K) ^ m / m.factorial
      = ((N * V ^ m * L.choose m : ℕ) : ℚ≥0) / Dn pp L := by
  have h1 : (Dn pp (L - m) : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Dn_pos pp hL _).ne'
  have h2 : (K : ℚ≥0) ≠ 0 := by unfold K; norm_num
  have h3 : (m.factorial : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have h4 : (L.choose m : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  rw [Dn_split pp L m h, div_pow]
  push_cast
  field_simp

/-- The numerators of the one-name polynomial of the fractional rule. -/
def uN (ws : List Weight) (v l e : ℕ) : ℕ :=
  (ws.map fun wt => if (if wt.e then 1 else 0) = e then
    (if l = 0 then wt.n * min v wt.w else wt.r * min v wt.w) else 0).sum

theorem unit_eq (ws : List Weight) (v l e : ℕ) (hl : l ≤ 1) (he : e ≤ 1) :
    unit ws v 1 l e = (uN ws v l e : ℚ≥0) / (if l = 0 then (v : ℚ≥0) else ((2048 * v : ℕ) : ℚ≥0)) := by
  unfold unit uN
  rw [if_pos ⟨rfl, hl, he⟩]
  induction ws with
  | nil => simp
  | cons wt ws ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    congr 1
    split_ifs <;> simp

theorem unit_zero (ws : List Weight) (v j l e : ℕ) (h : ¬ (j = 1 ∧ l ≤ 1 ∧ e ≤ 1)) : unit ws v j l e = 0 := by
  unfold unit
  rw [if_neg h]

/-- The numerator of the score of the fractional rule over `K v`. -/
def cNum (pen : ℕ) (ws : List Weight) (v : ℕ) : ℕ :=
  uN ws v 0 0 * 17 * 2048 + uN ws v 0 1 * 11 * 2048 + (uN ws v 1 0 + uN ws v 1 1) * 1000 * pen

theorem score_unit (pen : ℕ) (ws : List Weight) (v : ℕ) (hv : 0 < v) :
    score pen (unit ws v) = (cNum pen ws v : ℚ≥0) / ((K * v : ℕ) : ℚ≥0) := by
  unfold score cNum
  rw [unit_eq ws v 0 0 (by norm_num) (by norm_num), unit_eq ws v 0 1 (by norm_num) le_rfl,
    unit_eq ws v 1 0 le_rfl (by norm_num), unit_eq ws v 1 1 le_rfl le_rfl]
  apply NNRat.coe_injective
  unfold K
  push_cast
  try simp only [if_true, one_ne_zero, if_false]
  have hv'' : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  field_simp
  ring

/-! ### Polynomials -/
/-! ### Polynomials -/

/-- The coefficient of `Λ^i` of `row wt m`, times `m! 2^(11 i)`. -/
def Bc (wt : Weight) (m i : ℕ) : ℕ := if i ≤ m then wt.n ^ (m - i) * wt.r ^ i * m.choose i else 0

/-- `row wt m` packed: `Σ_i Bc m i x^i = (n + r x)^m`. -/
theorem Bc_pack (wt : Weight) (m x : ℕ) : ∑ i ∈ range (m + 1), Bc wt m i * x ^ i = (wt.n + wt.r * x) ^ m := by
  rw [add_comm wt.n, add_pow]
  refine sum_congr rfl fun i hi => ?_
  rw [Bc, if_pos (Nat.lt_succ_iff.mp (mem_range.mp hi)), Nat.cast_id]
  ring

/-- The scaled coefficient identity of one class: `row wt m` over the child scale is the integer
coefficient over the parent scale. -/
theorem row_coef (pp : Par) (hL : 0 < pp.Lv) (wt : Weight) (L m i l : ℕ) (hm : m ≤ L) (hi : i ≤ m)
    (hil : i ≤ l) :
    ((wt.n ^ (m - i) * wt.r ^ i : ℕ) : ℚ≥0) / ((2 ^ (11 * i) * (m - i).factorial * i.factorial : ℕ) : ℚ≥0)
        / sig pp (L - m) (l - i)
      = ((L.choose m * (wt.n ^ (m - i) * wt.r ^ i * m.choose i)) : ℕ) / sig pp L l := by
  have hs1 := sig_pos pp hL (L - m) (l - i)
  have hs2 := sig_pos pp hL L l
  have hd : 0 < 2 ^ (11 * i) * (m - i).factorial * i.factorial := by positivity
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  unfold sig
  have e1 : L.factorial = L.choose m * m.factorial * (L - m).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hm).symm
  have e2 : m.factorial = m.choose i * i.factorial * (m - i).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hi).symm
  have e3 : 2 ^ (11 * l) = 2 ^ (11 * i) * 2 ^ (11 * (l - i)) := by
    rw [← pow_add]; congr 1; omega
  rw [e3, e1, e2]
  ring

theorem row_ne (wt : Weight) (m j l e : ℕ) (h : ¬ (j = m ∧ l ≤ m ∧ e = if wt.e then m else 0)) :
    row wt m j l e = 0 := by
  unfold row
  rw [if_neg h]

/-- `smul` by a row picks its one name count and its early count. -/
theorem smul_row (wt : Weight) (m : ℕ) (Q : SPoly) (j l e : ℕ) :
    smul (row wt m) Q j l e
      = if m ≤ j ∧ (if wt.e then m else 0) ≤ e then
          ∑ i ∈ range (l + 1), row wt m m i (if wt.e then m else 0) * Q (j - m) (l - i) (e - if wt.e then m else 0)
        else 0 := by
  unfold smul
  by_cases h : m ≤ j ∧ (if wt.e then m else 0) ≤ e
  · rw [if_pos h, sum_eq_single m]
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (if wt.e then m else 0)]
      · intro c _ hc
        rw [row_ne wt m m i c (fun h' => hc h'.2.2), zero_mul]
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · intro b _ hb
      exact sum_eq_zero fun i _ => sum_eq_zero fun c _ => by
        rw [row_ne wt m b i c (fun h' => hb h'.1), zero_mul]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  · rw [if_neg h]
    refine sum_eq_zero fun b hb => sum_eq_zero fun i _ => sum_eq_zero fun c hc => ?_
    rw [mem_range] at hb hc
    rw [row_ne, zero_mul]
    rintro ⟨rfl, -, rfl⟩
    exact h ⟨by omega, by omega⟩

/-- The natural coefficient of the term `m` of the full enumeration, from the coefficients `B` of
its child. -/
def termA (wt : Weight) (L m : ℕ) (B : ℕ → ℕ → ℕ → ℕ) (j l e : ℕ) : ℕ :=
  if m ≤ j ∧ (if wt.e then m else 0) ≤ e then
    L.choose m * ∑ i ∈ range (l + 1), Bc wt m i * B (j - m) (l - i) (e - if wt.e then m else 0)
  else 0

/-- **One term of the full enumeration**, coefficientwise. -/
theorem term_coef (pp : Par) (hL : 0 < pp.Lv) (wt : Weight) (L m : ℕ) (hm : m ≤ L) (Q : SPoly)
    (B : ℕ → ℕ → ℕ → ℕ) (hQ : ∀ j l e, Q j l e = (B j l e : ℚ≥0) / sig pp (L - m) l) (j l e : ℕ) :
    smul (row wt m) Q j l e = (termA wt L m B j l e : ℚ≥0) / sig pp L l := by
  rw [smul_row]
  unfold termA
  by_cases h : m ≤ j ∧ (if wt.e then m else 0) ≤ e
  · rw [if_pos h, if_pos h, Nat.cast_mul, Nat.cast_sum, mul_div_assoc, sum_div, mul_sum]
    refine sum_congr rfl fun i hil => ?_
    have hil' : i ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hil)
    rw [hQ]
    unfold Bc
    generalize B (j - m) (l - i) (e - if wt.e then m else 0) = c
    by_cases hi : i ≤ m
    · rw [if_pos hi]
      have hrow : row wt m m i (if wt.e then m else 0)
          = ((wt.n ^ (m - i) * wt.r ^ i : ℕ) : ℚ≥0) / ((2 ^ (11 * i) * (m - i).factorial * i.factorial : ℕ) : ℚ≥0) := by
        unfold row
        rw [if_pos ⟨rfl, hi, rfl⟩]
      have key := row_coef pp hL wt L m i l hm hi hil'
      calc row wt m m i (if wt.e then m else 0) * ((c : ℚ≥0) / sig pp (L - m) (l - i))
          = (c : ℚ≥0) * (((wt.n ^ (m - i) * wt.r ^ i : ℕ) : ℚ≥0)
              / ((2 ^ (11 * i) * (m - i).factorial * i.factorial : ℕ) : ℚ≥0) / sig pp (L - m) (l - i)) := by
            rw [hrow]; ring
        _ = (c : ℚ≥0) * ((((L.choose m * (wt.n ^ (m - i) * wt.r ^ i * m.choose i)) : ℕ) : ℚ≥0)
              / sig pp L l) := by rw [key]
        _ = _ := by push_cast; ring
    · rw [if_neg hi, row_ne wt m m i _ (fun h' => hi h'.2.1)]
      simp
  · rw [if_neg h, if_neg h]
    simp

theorem termA_support (wt : Weight) (L m : ℕ) (hm : m ≤ L) (B : ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ j l e, L - m < l → B j l e = 0) (j l e : ℕ) (hl : L < l) : termA wt L m B j l e = 0 := by
  unfold termA
  by_cases h : m ≤ j ∧ (if wt.e then m else 0) ≤ e
  · rw [if_pos h]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi => ?_)
    unfold Bc
    by_cases him : i ≤ m
    · rw [if_pos him, hB _ _ _ (by omega), mul_zero]
    · rw [if_neg him, zero_mul]
  · rw [if_neg h]

theorem termA_le (wt : Weight) (L m : ℕ) (B : ℕ → ℕ → ℕ → ℕ) (Mb : ℕ) (hB : ∀ j l e, B j l e ≤ Mb)
    (j l e : ℕ) : termA wt L m B j l e ≤ ch L m * (wt.n + wt.r) ^ m * Mb := by
  unfold termA
  generalize (if wt.e then m else 0) = em
  by_cases h : m ≤ j ∧ em ≤ e
  · rw [if_pos h, ch_eq, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    calc ∑ i ∈ range (l + 1), Bc wt m i * B (j - m) (l - i) (e - em)
        ≤ ∑ i ∈ range (l + 1), Bc wt m i * Mb := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hB _ _ _)
      _ ≤ ∑ i ∈ range (l + m + 2), Bc wt m i * Mb :=
          sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ = ∑ i ∈ range (m + 1), Bc wt m i * Mb := by
          refine (sum_subset (range_subset_range.mpr (by omega)) fun i _ hi => ?_).symm
          rw [mem_range, not_lt] at hi
          rw [Bc, if_neg (by omega), zero_mul]
      _ = (wt.n + wt.r) ^ m * Mb := by
          rw [← sum_mul]
          have := Bc_pack wt m 1
          simp only [one_pow, mul_one] at this
          rw [this]
  · rw [if_neg h]
    exact Nat.zero_le _

/-- The table of the term `m` of the full enumeration at `x`. -/
def termP2 (wt : Weight) (L m x : ℕ) (U : P2) : P2 :=
  scale2 (ch L m * (wt.n + wt.r * x) ^ m) (shiftJ2 m (shiftE2 (if wt.e then m else 0) U))

theorem termP2_packs (wt : Weight) (L m x : ℕ) (hm : m ≤ L) (B : ℕ → ℕ → ℕ → ℕ)
    (hB : ∀ j l e, L - m < l → B j l e = 0) (U : P2) (hU : Packs (L - m) B x U) (j e : ℕ) :
    look (termP2 wt L m x U) j e = ∑ l ∈ range (L + 1), termA wt L m B j l e * x ^ l := by
  unfold termP2
  rw [look_scale2, look_shiftJ2, look_shiftE2, ch_eq]
  unfold termA
  by_cases h : m ≤ j ∧ (if wt.e then m else 0) ≤ e
  · rw [if_pos h.1, if_pos h.2, hU]
    simp_rw [if_pos h, mul_assoc, ← mul_sum]
    congr 1
    rw [cauchy (Bc wt m) (fun l => B (j - m) l (e - if wt.e then m else 0)) m (L - m) L x
      (fun i hi => by unfold Bc; rw [if_neg (by omega)]) (fun k hk => hB _ _ _ hk) (by omega), Bc_pack]
  · simp_rw [if_neg h, zero_mul, sum_const_zero]
    by_cases h1 : m ≤ j
    · rw [if_pos h1, if_neg (fun h2 => h ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, mul_zero]

/-! ### The fractional rule -/

/-- The table of the fractional rule at `x`. -/
def unitP2 (pp : Par) (ws : List Weight) (v L x : ℕ) : P2 :=
  let a := L.factorial * pp.Lv / v
  [[], [a * (uN ws v 0 0 + uN ws v 1 0 * x), a * (uN ws v 0 1 + uN ws v 1 1 * x)]]

/-- Its natural coefficients. -/
def unitA (pp : Par) (ws : List Weight) (v L : ℕ) (j l e : ℕ) : ℕ :=
  if j = 1 ∧ l ≤ 1 ∧ e ≤ 1 then uN ws v l e * (L.factorial * pp.Lv / v) else 0

theorem div_scale (a d s c : ℕ) (hd : 0 < d) (hs : 0 < s) (hc : 0 < c) (h : d ∣ s) :
    (a : ℚ≥0) / ((c * d : ℕ) : ℚ≥0) = ((a * (s / d) : ℕ) : ℚ≥0) / ((c * s : ℕ) : ℚ≥0) := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hs
  rw [Nat.mul_div_cancel_left k hd, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

theorem unit_coefs (pp : Par) (hL : 0 < pp.Lv) (ws : List Weight) (v L : ℕ) (hv : 0 < v) (hL1 : 1 ≤ L)
    (hd : L.factorial * pp.Lv % v = 0) : Coefs pp (unit ws v) L (unitA pp ws v L) := by
  have hs : 0 < L.factorial * pp.Lv := by positivity
  have h1 : v ∣ L.factorial * pp.Lv := Nat.dvd_of_mod_eq_zero hd
  have e0 : sig pp L 0 = 1 * (L.factorial * pp.Lv) := by unfold sig; ring
  have e1 : sig pp L 1 = 2048 * (L.factorial * pp.Lv) := by unfold sig; ring
  refine ⟨fun j l e => ?_, fun j l e hl => ?_⟩
  · by_cases h : j = 1 ∧ l ≤ 1 ∧ e ≤ 1
    · obtain ⟨rfl, hl, he⟩ := h
      rw [unit_eq ws v l e hl he]
      unfold unitA
      rw [if_pos (show 1 = 1 ∧ l ≤ 1 ∧ e ≤ 1 from ⟨rfl, hl, he⟩)]
      interval_cases l
      · rw [if_pos rfl, e0, ← div_scale _ _ _ _ hv hs one_pos h1, one_mul]
      · rw [if_neg one_ne_zero, e1, ← div_scale _ _ _ _ hv hs (by norm_num) h1]
    · rw [unit_zero ws v j l e h, unitA, if_neg h]
      simp
  · rw [unitA, if_neg (by omega)]

/-- The bound of the fractional rule. -/
def unitM (pp : Par) (ws : List Weight) (v L : ℕ) : ℕ :=
  L.factorial * pp.Lv / v * (uN ws v 0 0 + uN ws v 1 0 + uN ws v 0 1 + uN ws v 1 1)

theorem unit_le (pp : Par) (ws : List Weight) (v L j l e : ℕ) : unitA pp ws v L j l e ≤ unitM pp ws v L := by
  unfold unitA unitM
  split_ifs with h
  · rw [mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    obtain ⟨-, hl, he⟩ := h
    interval_cases l <;> interval_cases e <;> omega
  · exact Nat.zero_le _

theorem unit_packs (pp : Par) (ws : List Weight) (v L x : ℕ) (hL1 : 1 ≤ L) :
    Packs L (unitA pp ws v L) x (unitP2 pp ws v L x) := by
  intro j e
  have hsplit : ∀ f : ℕ → ℕ, (∀ l, 1 < l → f l = 0) →
      ∑ l ∈ range (L + 1), f l * x ^ l = f 0 + f 1 * x := by
    intro f hf
    rw [← sum_subset (range_subset_range.mpr (by omega : 2 ≤ L + 1)) (fun l _ hl => by
      rw [mem_range, not_lt] at hl; rw [hf l (by omega), zero_mul])]
    simp [sum_range_succ]
  rw [hsplit _ (fun l hl => by rw [unitA, if_neg (by omega)])]
  unfold unitA unitP2 look
  rcases j with _ | _ | j
  · simp
  · rcases e with _ | _ | e <;> simp <;> ring
  · simp

/-! ### One node -/

/-- The number of names the widest class can take at a node. -/
def topN (w v L : ℕ) : ℕ := min L ((v + w - 1) / w)

/-- The selection value of a class. -/
def valQ (pen : ℚ≥0) (wt : Weight) : ℚ≥0 :=
  (wt.n : ℚ≥0) * (if wt.e = true then 11 / 1000 else 17 / 1000) + (wt.r : ℚ≥0) / 2048 * pen

/-- The score of the full enumeration at a node. -/
def fS (pen : ℚ≥0) (wt : Weight) (rest : List Weight) (v L : ℕ) : ℚ≥0 :=
  ∑ m ∈ range (topN wt.w v L + 1), (solve pen rest ((v : ℤ) - wt.w * m) (L - m)).2 * valQ pen wt ^ m / m.factorial

/-- The polynomial of the full enumeration at a node. -/
def fullS (pen : ℚ≥0) (wt : Weight) (rest : List Weight) (v L : ℕ) : SPoly := fun j l e =>
  ∑ m ∈ range (topN wt.w v L + 1), smul (row wt m) (solve pen rest ((v : ℤ) - wt.w * m) (L - m)).1 j l e

theorem solve_nil (pen : ℚ≥0) (v L : ℕ) (hv : 0 < v) : solve pen [] v L = (szero, 0) := by
  simp only [solve]
  rw [if_neg (by omega)]

theorem solve_narrow (pen : ℚ≥0) (wt : Weight) (rest : List Weight) (v L : ℕ) (hv : 0 < v) (hw : wt.w * L < v) :
    solve pen (wt :: rest) v L = (szero, 0) := by
  simp only [solve]
  rw [if_neg (by omega), if_pos (by exact_mod_cast hw)]

theorem solve_cons (pen : ℚ≥0) (wt : Weight) (rest : List Weight) (v L : ℕ) (hv : 0 < v) (hw : ¬ wt.w * L < v) :
    solve pen (wt :: rest) v L =
      if score pen (unit (wt :: rest) v) < min (fS pen wt rest v L) 1 then
        (unit (wt :: rest) v, score pen (unit (wt :: rest) v))
      else if 1 < fS pen wt rest v L then (sone, 1) else (fullS pen wt rest v L, fS pen wt rest v L) := by
  have hw0 : 0 < wt.w := by
    rcases Nat.eq_zero_or_pos wt.w with h | h
    · rw [h, zero_mul] at hw; omega
    · exact h
  have htop : min L (((v : ℤ) + wt.w - 1) / wt.w).toNat = topN wt.w v L := by
    unfold topN
    have e1 : ((v : ℤ) + wt.w - 1) = ((v + wt.w - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ v + wt.w)]; ring
    rw [e1, ← Int.natCast_ediv, Int.toNat_natCast]
  simp only [solve]
  rw [if_neg (by omega), if_neg (by exact_mod_cast hw), htop, Int.toNat_natCast]
  rfl

theorem topN_le (w v L : ℕ) : topN w v L ≤ L := min_le_left _ _

/-- The tables of the full enumeration at `x`, from the tables of the children. -/
def fullP2 (wt : Weight) (L x : ℕ) (Us : List P2) : P2 := sumIdx2 (fun m U => termP2 wt L m x U) Us 0

theorem full_packs (wt : Weight) (L x n : ℕ) (hn : n ≤ L + 1) (Us : List P2) (hlen : Us.length = n)
    (Bf : ℕ → ℕ → ℕ → ℕ → ℕ) (hB : ∀ m < n, ∀ j l e, L - m < l → Bf m j l e = 0)
    (hU : ∀ m < n, Packs (L - m) (Bf m) x (Us.getD m [])) :
    Packs L (fun j l e => ∑ m ∈ range n, termA wt L m (Bf m) j l e) x (fullP2 wt L x Us) := by
  intro j e
  unfold fullP2
  rw [look_sumIdx2 _ [] Us 0 j e, hlen]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.mp hm
  rw [zero_add]
  exact termP2_packs wt L m x (by omega) (Bf m) (hB m hm') _ (hU m hm') j e

/-- The sum of `f (k + i) x_i` over a list of numbers. -/
def sumIdxN (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, k => f k x + sumIdxN f xs (k + 1)

theorem sumIdxN_eq (f : ℕ → ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    sumIdxN f xs k = ∑ i ∈ range xs.length, f (k + i) (xs.getD i 0) := by
  induction xs generalizing k with
  | nil => simp [sumIdxN]
  | cons x xs ih =>
    rw [sumIdxN, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    congr 1
    exact sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]

/-- The bound of the full enumeration from the bounds of the children. -/
def fullM (wt : Weight) (L : ℕ) (Ms : List ℕ) : ℕ := sumIdxN (fun m M => ch L m * (wt.n + wt.r) ^ m * M) Ms 0

/-- **One node** from the lookup `child` of the next class level: the score always, the tables
when `want`.  `none` when a child is missing, a table is missing where one is needed, or a
divisibility fails. -/
def nodeVal (pp : Par) (child : ℕ → ℕ → Option Entry) (ws : List Weight) (v L : ℕ) (want : Bool) :
    Option Entry :=
  match ws with
  | [] => some (zeroE want)
  | wt :: rest =>
    if wt.w * L < v then some (zeroE want)
    else
      match optRange (childAt pp child wt.w v L) (topN wt.w v L + 1) 0 with
      | none => none
      | some ks =>
        let nf := nfAux (Vc pp.pen wt) L 0 ks
        let cn := cNum pp.pen (wt :: rest) v
        if cn * Dn pp L < nf * (K * v) ∧ cn < K * v then
          if cn * Dn pp L % (K * v) = 0 ∧ L.factorial * pp.Lv % v = 0 then
            some ⟨cn * Dn pp L / (K * v),
              if want then some (unitP2 pp (wt :: rest) v L pp.X, unitM pp (wt :: rest) v L) else none⟩
          else none
        else if Dn pp L < nf then
          some ⟨Dn pp L, if want then some (one2 (sig pp L 0), sig pp L 0) else none⟩
        else if want then
          (optUs ks).map fun Us =>
            ⟨nf, some (fullP2 wt L pp.X (Us.map Prod.fst), fullM wt L (Us.map Prod.snd))⟩
        else some ⟨nf, none⟩

/-- **Correctness of one node.** -/
theorem nodeVal_rep (pp : Par) (hL : 0 < pp.Lv) (ws : List Weight) (child : ℕ → ℕ → Option Entry)
    (hchild : ∀ v L x, 0 < v → child v L = some x → Rep pp ws.tail v L x) (v L : ℕ) (hv : 0 < v)
    (want : Bool) (x : Entry) (h : nodeVal pp child ws v L want = some x) : Rep pp ws v L x := by
  cases ws with
  | nil =>
    simp only [nodeVal, Option.some.injEq] at h
    subst h
    exact rep_zero pp [] v L want (solve_nil _ v L hv)
  | cons wt rest =>
    dsimp only [nodeVal] at h
    by_cases hw : wt.w * L < v
    · rw [if_pos hw, Option.some.injEq] at h
      subst h
      exact rep_zero pp _ v L want (solve_narrow _ wt rest v L hv hw)
    rw [if_neg hw] at h
    have hL1 : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · rw [h0, mul_zero] at hw; omega
      · exact h0
    cases hk : optRange (childAt pp child wt.w v L) (topN wt.w v L + 1) 0 with
    | none => rw [hk] at h; cases h
    | some ks =>
    rw [hk] at h
    dsimp only at h
    obtain ⟨hlen, hks⟩ := optRange_spec _ _ _ _ hk
    have hrep : ∀ m < topN wt.w v L + 1,
        Rep pp rest ((v : ℤ) - wt.w * m) (L - m) (ks.getD m dfl) := fun m hm =>
      childAt_rep pp hL rest child hchild wt.w v L m _ (by simpa using hks m hm)
    set nf := nfAux (Vc pp.pen wt) L 0 ks with hnf
    set cn := cNum pp.pen (wt :: rest) v with hcn
    have hD := Dn_pos pp hL L
    have hKv : 0 < K * v := by unfold K; omega
    have hf : fS pp.pen wt rest v L = (nf : ℚ≥0) / Dn pp L := by
      unfold fS
      rw [hnf, nfAux_eq, hlen, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun m hm => ?_
      have hm' := mem_range.mp hm
      rw [(hrep m hm').1, valQ, value_eq, zero_add, ch_eq]
      exact term_eq pp hL L m _ _ ((Nat.lt_succ_iff.mp hm').trans (topN_le _ _ _))
    have hc : score pp.pen (unit (wt :: rest) v) = (cn : ℚ≥0) / ((K * v : ℕ) : ℚ≥0) := score_unit _ _ _ hv
    have hiff : score pp.pen (unit (wt :: rest) v) < min (fS pp.pen wt rest v L) 1
        ↔ cn * Dn pp L < nf * (K * v) ∧ cn < K * v := by
      rw [hc, hf, lt_min_iff, div_lt_div_iff₀ (by positivity) (by positivity),
        div_lt_one (by positivity)]
      norm_cast
    have hone : 1 < fS pp.pen wt rest v L ↔ Dn pp L < nf := by
      rw [hf, one_lt_div (by positivity)]
      norm_cast
    have hS := solve_cons pp.pen wt rest v L hv hw
    by_cases hu : cn * Dn pp L < nf * (K * v) ∧ cn < K * v
    · rw [if_pos hu] at h
      by_cases hdv : cn * Dn pp L % (K * v) = 0 ∧ L.factorial * pp.Lv % v = 0
      · rw [if_pos hdv, Option.some.injEq] at h
        subst h
        rw [Rep, hS, if_pos (hiff.mpr hu)]
        refine ⟨?_, fun P M hU => ?_⟩
        · rw [hc]
          dsimp only
          rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hdv.1) (by positivity)]
          have h1 : (Dn pp L : ℚ≥0) ≠ 0 := by positivity
          have h2 : ((K * v : ℕ) : ℚ≥0) ≠ 0 := by positivity
          push_cast at h2 ⊢
          field_simp
        · cases want
          · cases hU
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hU
            obtain ⟨rfl, rfl⟩ := hU
            exact ⟨_, unit_coefs pp hL _ v L hv hL1 hdv.2, unit_packs pp _ v L _ hL1, unit_le pp _ v L⟩
      · rw [if_neg hdv] at h
        cases h
    · rw [if_neg hu] at h
      have hnu : ¬ score pp.pen (unit (wt :: rest) v) < min (fS pp.pen wt rest v L) 1 := fun h' => hu (hiff.mp h')
      by_cases ho : Dn pp L < nf
      · rw [if_pos ho, Option.some.injEq] at h
        subst h
        have := rep_one pp hL (wt :: rest) 0 le_rfl L
        rw [Rep, hS, if_neg hnu, if_pos (hone.mpr ho)]
        refine ⟨(div_self (by positivity)).symm, fun P M hU => ?_⟩
        cases want
        · cases hU
        · have h0 := this.2 P M hU
          simp only [solve, le_refl, ↓reduceIte] at h0
          exact h0
      · rw [if_neg ho] at h
        rw [Rep, hS, if_neg hnu, if_neg (fun h' => ho (hone.mp h'))]
        cases want
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨hf, fun P M hU => by cases hU⟩
        · simp only [↓reduceIte] at h
          cases hU : optUs ks with
          | none => rw [hU] at h; cases h
          | some Us =>
          rw [hU, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hUl, hUs⟩ := optUs_spec ks Us hU
          refine ⟨hf, fun P M hPS => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hPS
          obtain ⟨rfl, rfl⟩ := hPS
          have hA : ∀ m, ∃ B, m < topN wt.w v L + 1 →
              Coefs pp (solve pp.pen rest ((v : ℤ) - wt.w * m) (L - m)).1 (L - m) B
                ∧ Packs (L - m) B pp.X (Us.getD m ([], 0)).1 ∧ ∀ j l e, B j l e ≤ (Us.getD m ([], 0)).2 := by
            intro m
            by_cases hm : m < topN wt.w v L + 1
            · obtain ⟨B, hB⟩ := (hrep m hm).2 _ _ (by rw [hUs m (by omega)])
              exact ⟨B, fun _ => hB⟩
            · exact ⟨fun _ _ _ => 0, fun h' => absurd h' hm⟩
          choose Bf hBf using hA
          have hn : topN wt.w v L + 1 ≤ L + 1 := Nat.succ_le_succ (topN_le _ _ _)
          have hlenU : Us.length = topN wt.w v L + 1 := by rw [hUl, hlen]
          refine ⟨fun j l e => ∑ m ∈ range (topN wt.w v L + 1), termA wt L m (Bf m) j l e,
            ⟨fun j l e => ?_, fun j l e hl => ?_⟩, ?_, fun j l e => ?_⟩
          · show fullS _ wt rest v L j l e = _
            unfold fullS
            rw [Nat.cast_sum, sum_div]
            refine sum_congr rfl fun m hm => ?_
            have hm' := mem_range.mp hm
            exact term_coef pp hL wt L m ((Nat.lt_succ_iff.mp hm').trans (topN_le _ _ _)) _ _
              ((hBf m hm').1.1) j l e
          · refine sum_eq_zero fun m hm => ?_
            have hm' := mem_range.mp hm
            exact termA_support wt L m ((Nat.lt_succ_iff.mp hm').trans (topN_le _ _ _)) _
              (hBf m hm').1.2 j l e hl
          · refine full_packs wt L pp.X _ hn _ (by simp [hlenU]) Bf (fun m hm => (hBf m hm).1.2)
              (fun m hm => ?_)
            rw [getD_map0 Prod.fst Us m ([], 0) [] rfl]
            exact (hBf m hm).2.1
          · unfold fullM
            rw [sumIdxN_eq, List.length_map, hlenU]
            refine sum_le_sum fun m hm => ?_
            have hm' := mem_range.mp hm
            rw [zero_add, getD_map0 Prod.snd Us m ([], 0) 0 rfl]
            exact termA_le wt L m (Bf m) _ (hBf m hm').2.2 j l e

#print axioms nodeVal_rep

end Uniform2754.IncompleteSolveEval
