import Uniform2754ChainDetailed

/-!
Statement and proofs; built by the lead before landing.

Statement first. Cell-independent pieces of the 40-cell `49`-lane `Moment.fee` store of the Product cells (note A33, sections 1 and 2): no table data.
Namespace `Uniform2754.ChainDetailed.Product`. Adapted from `Uniform2754ChainDetailed` (`Page`, `Sparse`, `state`, `invariant`, `symm`, `book`) and
`Uniform2754ChainBinsBlend` (`blend`, `blendLe`, `memoLe`, `blendSymm`, `blendPos`), and `Uniform2754ChainCompactMixRoute` (`Mix.State`); changes:
* `Supported q j s` (the detailed support, caps `(8, 9, 4)`): `s.k <= min q 8`, `count s <= min q 9`, and by block `j`: `j = 0` root `1 <= s.k`, `x = y = h = w = 0`;
  `j = 1` `h = w = 0`; `j = 2` `w = 0`; `j = 3` and `j = 11` any `w` (the cap bounds it); `4 <= j <= 10` `w = 0 or w = min q 9 - k - x - y - h`; `j <= 11`;
* the store page is `ChainDetailed.Page` (`j`, state, lane `r`), the lane `r` taking the place of the group index of `ChainDetailed.table`;
* `fallbackWeight q s := rho^(n+h) * g^(2(x+y)+h)` with `rho = 40/39`, `g = 111/100`, `n = q-k-x-y-h`, and `fallback q R b s i := fallbackWeight q (state s) * R b (state s).k`
  (the refunded scalar bank, independent of the lane), `detailed p b s i := p b (state s) i` (no guard table: the guard block `j = 11` is a page row), and
  `book q R p := blend (supportOf q) (detailed p) (fallback q R)`;
* lemmas: `detailed_symm`, `fallback_symm`, `book_symm` (as `ChainDetailed.symm`), `fallbackWeight_nn`, `book_nonneg` (as `blendPos`), `book_le_fallback`, `book_le_detailed`
  (as `blendLe`, `memoLe`);
* the lane clamp `cl r d` (`0` if `r = 0`, else `min 48 (max 0 (r+d))`), `cl_zero`, `cl_le`, `cl_mono`; `AntiLane V` (`V j s (r+1) <= V j s r` for `r < 48`, the `antiOK` check) and `AntiLane.le`;
* the per-step inequality as definitions: `laneMix V j s' r shift E := E 0 * V j s' 0 + sum_{v<20} E (v+1) * V j s' (cl r (v+1-5+shift))`, `Item` (weight, shift, successors with their
  20-bit rounding vectors `E`), `Item.value`, `stepSum V j r payment items`, and `StepHolds V j s r payment items : stepSum V (j+1) r payment items <= 2^68 * V j s r` (the `stepOK` row of
  note A33 2.2, `p_{j+1}+20+60-68 = p_j`), with `laneMix_mono` (the successor values may be replaced by larger ones when `E >= 0`) and `StepHolds.mono`.
The offers, payments and successor lists (`offers(q,u,j,k,x,y,h,w,rad)`) are cell data and are not defined here.
Open inputs: none for the lemmas; `Supported` is a definition. `rad`, `R`, the tables `V`, `Product.Checks` and the physical comparison are the next pieces.
Joint satisfiability: `V := fun _ _ _ => 0`, `R := fun _ _ => 0` give `AntiLane`, `StepHolds` with `payment = 0` and `book` nonneg.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

/-- The detailed support of note A33 1.2, caps `(8, 9, 4)`. -/
def Supported (q j : ℕ) (s : Mix.State) : Prop :=
  j ≤ 11 ∧ s.k ≤ min q 8 ∧ Mix.count s ≤ min q 9 ∧
  (if j = 0 then 1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0
   else if j = 1 then s.h = 0 ∧ s.w = 0
   else if j = 2 then s.w = 0
   else if j = 3 ∨ j = 11 then True
   else s.w = 0 ∨ s.w = min q 9 - s.k - s.x - s.y - s.h)

theorem Supported.count_le {q j : ℕ} {s : Mix.State} (h : Supported q j s) : Mix.count s ≤ min q 9 := h.2.2.1
theorem Supported.k_le {q j : ℕ} {s : Mix.State} (h : Supported q j s) : s.k ≤ min q 8 := h.2.1
theorem Supported.block_le {q j : ℕ} {s : Mix.State} (h : Supported q j s) : j ≤ 11 := h.1
theorem Supported.root {q : ℕ} {s : Mix.State} (h : Supported q 0 s) :
    1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0 := by
  have := h.2.2.2
  rw [if_pos rfl] at this
  exact this

variable {H : Type} [Fintype H] [DecidableEq H]

def rho : ℚ := 40/39
def gg : ℚ := 111/100

/-- The number of free slots `n = q - k - x - y - h`. -/
def slack (q : ℕ) (s : Mix.State) : ℕ := q - s.k - s.x - s.y - s.h

def fallbackWeight (q : ℕ) (s : Mix.State) : ℚ := rho^(slack q s + s.h) * gg^(2*(s.x+s.y)+s.h)

def supportOf (q : ℕ) : Support H := fun b s => Supported q b (state s)

/-- The detailed lane page seen as a table (the lane `r` is the index). -/
def detailed (p : Page) : ℕ → Table H := fun b s i => p b (state s) i

/-- The refunded scalar bank, independent of the lane. -/
def fallback (q : ℕ) (R : ℕ → ℕ → ℚ) : ℕ → Table H := fun b s _ => fallbackWeight q (state s) * R b (state s).k

def book (q : ℕ) (R : ℕ → ℕ → ℚ) (p : Page) : ℕ → Table H :=
  blend (supportOf q) (detailed p) (fallback q R)

theorem detailed_symm (p : Page) (b : ℕ) : Group.Symm (detailed (H:=H) p b) := by
  intro e s
  exact congrArg (p b) (invariant s e)

theorem fallback_symm (q : ℕ) (R : ℕ → ℕ → ℚ) (b : ℕ) : Group.Symm (fallback (H:=H) q R b) := by
  intro e s
  funext i
  unfold fallback
  rw [invariant s e]

theorem book_symm (q : ℕ) (R : ℕ → ℕ → ℚ) (p : Page) (b : ℕ) :
    Group.Symm (book (H:=H) q R p b) := by
  refine blendSymm (fun e s => by simp [supportOf,invariant]) (detailed_symm p b) (fallback_symm q R b)

theorem fallbackWeight_nn (q : ℕ) (s : Mix.State) : 0 ≤ fallbackWeight q s := by
  unfold fallbackWeight rho gg
  positivity

theorem book_nonneg (q : ℕ) (R : ℕ → ℕ → ℚ) (p : Page)
    (hp : ∀ b s, Supported q b s → ∀ i, 0 ≤ p b s i) (hR : ∀ b k, 0 ≤ R b k)
    (b : ℕ) (s : H → Kind) (i : ℕ) : 0 ≤ book q R p b s i :=
  blendPos (fun s h i => hp b (state s) h i)
    (fun s i => mul_nonneg (fallbackWeight_nn q (state s)) (hR b _)) s i

theorem book_le_fallback (q : ℕ) (R : ℕ → ℕ → ℚ) (p : Page) (b : ℕ) (s : H → Kind) (i : ℕ) :
    book q R p b s i ≤ fallback q R b s i :=
  blendLe (supportOf q) (detailed p) (fallback q R) b s i

theorem book_le_detailed (q : ℕ) (R : ℕ → ℕ → ℚ) (p : Page) {b : ℕ} {s : H → Kind}
    (h : Supported q b (state s)) (i : ℕ) : book q R p b s i ≤ detailed p b s i :=
  memoLe (D:=supportOf q) (detailed p) (fallback q R) h i

/-- The clamped lane map of the step check. -/
def cl (r : ℕ) (d : ℤ) : ℕ := if r = 0 then 0 else (min 48 (max 0 ((r:ℤ)+d))).toNat

theorem cl_zero (d : ℤ) : cl 0 d = 0 := if_pos rfl

theorem cl_le (r : ℕ) (d : ℤ) : cl r d ≤ 48 := by
  unfold cl
  split <;> omega

theorem cl_mono (r : ℕ) {d d' : ℤ} (h : d ≤ d') : cl r d ≤ cl r d' := by
  unfold cl
  split <;> omega

/-- Lane antitonicity (`antiOK`). -/
def AntiLane (V : Page) : Prop := ∀ j s r, r < 48 → V j s (r+1) ≤ V j s r

theorem AntiLane.le {V : Page} (h : AntiLane V) (j : ℕ) (s : Mix.State) {r r' : ℕ} (hr : r ≤ r')
    (h48 : r' ≤ 48) : V j s r' ≤ V j s r := by
  induction r', hr using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h j s n (by omega)).trans (ih (by omega))

/-- One offer: its weight, its shift and its successors with the `21` rounded outcome weights. -/
structure Item where
  wt : ℚ
  shift : ℕ
  succ : List (Mix.State × (ℕ → ℚ))

def laneMix (V : Page) (j : ℕ) (s : Mix.State) (r shift : ℕ) (E : ℕ → ℚ) : ℚ :=
  E 0 * V j s 0 + ∑ ν ∈ Finset.range 20, E (ν+1) * V j s (cl r (((ν:ℤ)+1) - 5 + (shift:ℤ)))

def Item.value (V : Page) (j r : ℕ) (it : Item) : ℚ :=
  it.wt * (it.succ.map fun p => laneMix V j p.1 r it.shift p.2).sum

def stepSum (V : Page) (j r : ℕ) (payment : ℚ) (items : List Item) : ℚ :=
  payment + (items.map (Item.value V j r)).sum

/-- The `stepOK` row at lane `r` of block `j` (the successor table is block `j+1`). -/
def StepHolds (V : Page) (j : ℕ) (s : Mix.State) (r : ℕ) (payment : ℚ) (items : List Item) : Prop :=
  stepSum V (j+1) r payment items ≤ 2^68 * V j s r

theorem laneMix_mono {V W : Page} (j : ℕ) (s : Mix.State) (r shift : ℕ) {E : ℕ → ℚ}
    (hE : ∀ ν, 0 ≤ E ν) (h : ∀ s r, V j s r ≤ W j s r) :
    laneMix V j s r shift E ≤ laneMix W j s r shift E := by
  unfold laneMix
  refine add_le_add (mul_le_mul_of_nonneg_left (h _ _) (hE _)) (sum_le_sum fun ν _ => ?_)
  exact mul_le_mul_of_nonneg_left (h _ _) (hE _)

theorem Item.value_mono {V W : Page} (j r : ℕ) (it : Item) (hwt : 0 ≤ it.wt)
    (hE : ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν) (h : ∀ s r, V j s r ≤ W j s r) :
    it.value V j r ≤ it.value W j r := by
  unfold Item.value
  refine mul_le_mul_of_nonneg_left ?_ hwt
  apply List.sum_le_sum
  intro p hp
  exact laneMix_mono j p.1 r it.shift (hE _ (by simpa using hp)) h

theorem stepSum_mono {V W : Page} (j r : ℕ) (payment : ℚ) (items : List Item)
    (hwt : ∀ it ∈ items, 0 ≤ it.wt) (hE : ∀ it ∈ items, ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν)
    (h : ∀ s r, V j s r ≤ W j s r) : stepSum V j r payment items ≤ stepSum W j r payment items := by
  unfold stepSum
  refine add_le_add le_rfl (List.sum_le_sum ?_)
  intro x hx
  obtain ⟨it,hit,rfl⟩ := List.mem_map.mp hx
  exact it.value_mono j r (hwt it hit) (hE it hit) h

theorem StepHolds.mono {V W : Page} {j : ℕ} {s : Mix.State} {r : ℕ} {payment : ℚ} {items : List Item}
    (hwt : ∀ it ∈ items, 0 ≤ it.wt) (hE : ∀ it ∈ items, ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν)
    (hs : StepHolds W j s r payment items) (hle : ∀ s r, V (j+1) s r ≤ W (j+1) s r)
    (hV : V j s r = W j s r) : StepHolds V j s r payment items := by
  unfold StepHolds at *
  rw [hV]
  exact (stepSum_mono (j+1) r payment items hwt hE hle).trans hs

#print axioms Supported.root
#print axioms book_symm
#print axioms book_nonneg
#print axioms book_le_fallback
#print axioms book_le_detailed
#print axioms cl_le
#print axioms cl_mono
#print axioms AntiLane.le
#print axioms laneMix_mono
#print axioms StepHolds.mono
end
end Uniform2754.ChainDetailed.Product
