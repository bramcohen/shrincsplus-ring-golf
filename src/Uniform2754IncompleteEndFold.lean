import Uniform2754IncompleteLaw
/-!
The last words of the Incomplete suffix, cuts 36, 40 and 44, as block folds (judeallred-f1, CH40b).

`pack_join_incomp_end.cpp` prices the last eight positions (two rank words and the guard) by an
upper bivariate polynomial: degree `h` counts used labels and `r` marked labels.  This file states
that calculation over `Uniform2754.BlockFold`, in the same shape as the cuts 28 and 32
(`Uniform2754IncompleteBlockFold`): a kernel per word, a seed and a row bound.

* `End` is the state `(k, h, r)`: `k` centers entering the word, and the coefficient of
  `labels ^ h * marked ^ r` of the value-to-go.  A vector `Vec End ℚ≥0` is a family of polynomials
  indexed by the live count, and it is all that passes between words.
* A word block (`wordKernel`) multiplies three things: the word table (`endDist`: `k` centers and
  `n` fresh labels with divisor `n !` leave `i` survivors with failure mask `m`, each fresh label
  paying its first-position price, unmarked or marked), the repair polynomial of the failed slots
  (`repair`, a product of `spot` polynomials weighted by the interval-list counts `rho`), and the
  next vector at `i`.
* `guardSeed` is the terminal vector: `i` survivors and `d` new guard contributors at the invoice
  `bill i d` (`billOf`: a closed form in the merged invoice), the new ones paying at the guard.
* `payKernel` is the entry of cut 40: the `k` incoming centers pay at the cut as an unordered set.
* `cut44` is the whole price at cut 44: a closed form in the invoice, with no word.
* `chain36 = [second word, first word]`, `chain40 = [second word, pay]`; `rowBound` is the
  generic statement that a block-by-block valid list of stored vectors dominates the exact fold.

The marked prices are eighth roots in the source; here `price` is a parameter (a pair of upper
bounds per position).  The word law is the Lean-generated `IncompleteLaw.spec32`
(digits at most 7, sum 12, weight 2025), which is the law of both last words.

No statement here links the exact fold to the archived binary64 outputs.
-/
namespace Uniform2754.IncompleteEndFold

open Finset BlockFold IncompleteWord

/-- The state: centers entering the word, and a coefficient index (labels, marked). -/
structure End where
  k : ℕ
  h : ℕ
  r : ℕ
deriving DecidableEq, Repr

/-- A bivariate polynomial by coefficients: labels, marked. -/
abbrev Poly := ℕ → ℕ → ℚ≥0

def pone : Poly := fun h r => if h = 0 ∧ r = 0 then 1 else 0

def pmul (x y : Poly) : Poly := fun h r =>
  ∑ h1 ∈ range (h + 1), ∑ r1 ∈ range (r + 1), x h1 r1 * y (h - h1) (r - r1)

/-- `base * (p.1 + p.2 * marked) ^ n * labels ^ n`: `n` labels, each unmarked at `p.1` or marked
at `p.2`. -/
def lin (base : ℚ≥0) (p : ℚ≥0 × ℚ≥0) (n : ℕ) : Poly := fun h r =>
  if h = n then base * ((n.choose r : ℕ) * p.1 ^ (n - r) * p.2 ^ r) else 0

/-- **Closed form.**  Forgetting the marks, `n` labels cost `base * (p.1 + p.2) ^ n`. -/
theorem lin_sum (base : ℚ≥0) (p : ℚ≥0 × ℚ≥0) (n : ℕ) :
    ∑ r ∈ range (n + 1), lin base p n n r = base * (p.1 + p.2) ^ n := by
  unfold lin
  simp only [if_true]
  rw [← mul_sum, add_comm p.1 p.2, add_pow]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  ring

/-- The repair polynomial of one failed slot: `h` witnesses in one of `rho h` minimal interval
lists, a single one at the slot's own date and several one date later. -/
def spot (rho : ℕ → ℚ≥0) (price : ℕ → ℚ≥0 × ℚ≥0) (cap pos : ℕ) : Poly := fun h r =>
  if 1 ≤ h ∧ h ≤ cap then lin (rho h) (price (pos + if 1 < h then 1 else 0)) h h r else 0

/-- The repair polynomial of a failure mask: the product over its failed slots. -/
def repair (rho : ℕ → ℚ≥0) (price : ℕ → ℚ≥0 × ℚ≥0) (cap b m : ℕ) : Poly :=
  ((List.range 4).filter fun j => m.testBit j).foldr (fun j acc => pmul (spot rho price cap (b + j + 1)) acc) pone

/-- The priced law of a fresh label: an activation at slot `j` at the price of position `b + j`,
and at the first word a paid center at position zero. -/
def freshLaw (p : ℕ → ℚ≥0) (pr : ℕ → ℚ≥0) (b : ℕ) (paid : Bool) : Law := fun M s =>
  (if paid then pr 0 * live p 0 M s else 0) + ∑ j ∈ range 4, pr (b + j) * fresh p j M s

/-- A sub-distribution over (failure mask, survivors, marked labels). -/
abbrev MDist := ℕ → ℕ → ℕ → ℚ≥0

/-- One more fresh label, unmarked (`L0`) or marked (`L1`). -/
def mpush (L0 L1 : Law) (ratio : ℚ≥0) (src : MDist) : MDist := fun M I R =>
  push L0 0 ratio (fun m i => src m i R) M I
    + if 0 < R then push L1 0 ratio (fun m i => src m i (R - 1)) M I else 0

/-- `k` centers, then `n` fresh labels with the ordering divisor. -/
def endDist (p : ℕ → ℚ≥0) (fee : ℚ≥0) (L0 L1 : Law) (k : ℕ) : ℕ → MDist
  | 0 => fun M I R => if R = 0 then start p fee 0 k M I else 0
  | n + 1 => mpush L0 L1 ((n + 1 : ℚ≥0)⁻¹) (endDist p fee L0 L1 k n)

/-- The parameters of a word block.  `table k n m i r`: `k` centers and `n` fresh labels, `r` of
them marked, leave `i` survivors with failure mask `m`. -/
structure WordBlock where
  cap : ℕ
  b : ℕ
  guard : Bool
  price : ℕ → ℚ≥0 × ℚ≥0
  rho : ℕ → ℚ≥0
  table : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ≥0

/-- The word table of a Lean-generated law. -/
def tableOf (S : IncompleteLaw.Spec) (price : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (k n m i r : ℕ) : ℚ≥0 :=
  ∑ w ∈ range S.count, endDist (S.comp w) (S.fee w)
    (freshLaw (S.comp w) (fun x => (price x).1) b paid) (freshLaw (S.comp w) (fun x => (price x).2) b paid) k n m i r

/-- One word of the fold.  In the guard word the new guard contributors must fit the capacity
left by the centers and fresh labels of the word. -/
def wordKernel (B : WordBlock) : Kernel End ℚ≥0 := fun F s =>
  ∑ m ∈ range 16, ∑ n ∈ range (B.cap - s.k + 1), ∑ i ∈ range (n + s.k + 1),
    ∑ h1 ∈ range (s.h + 1), ∑ r0 ∈ range (s.r + 1), ∑ r1 ∈ range (s.r + 1),
      if s.k ≤ B.cap ∧ n + h1 ≤ s.h ∧ r0 + r1 ≤ s.r ∧ (B.guard = true → s.h - n - h1 + s.k + n ≤ B.cap) then
        B.table s.k n m i r0 * repair B.rho B.price B.cap B.b m h1 r1 * F ⟨i, s.h - n - h1, s.r - r0 - r1⟩
      else 0

/-- The entry of cut 40: `k` incoming centers pay at the cut, as an unordered set. -/
def payKernel (cap : ℕ) (p : ℚ≥0 × ℚ≥0) : Kernel End ℚ≥0 := fun F s =>
  if s.k = 0 then
    ∑ k ∈ range (cap + 1), ∑ r1 ∈ range (s.r + 1),
      if k ≤ s.h then lin (k.factorial : ℚ≥0)⁻¹ p k k r1 * F ⟨k, s.h - k, s.r - r1⟩ else 0
  else 0

/-- The blocks of the last words. -/
inductive Stage
  | word (B : WordBlock)
  | pay (cap : ℕ) (p : ℚ≥0 × ℚ≥0)

def kernel : Stage → Kernel End ℚ≥0
  | .word B => wordKernel B
  | .pay cap p => payKernel cap p

theorem wordKernel_mono (B : WordBlock) : Mono (wordKernel B) := by
  intro F F' h s
  unfold wordKernel
  refine sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun i _ => sum_le_sum fun h1 _ =>
    sum_le_sum fun r0 _ => sum_le_sum fun r1 _ => ?_
  split_ifs
  · exact mul_le_mul' le_rfl (h _)
  · exact le_rfl

theorem payKernel_mono (cap : ℕ) (p : ℚ≥0 × ℚ≥0) : Mono (payKernel cap p) := by
  intro F F' h s
  unfold payKernel
  split_ifs
  · refine sum_le_sum fun k _ => sum_le_sum fun r1 _ => ?_
    split_ifs
    · exact mul_le_mul' le_rfl (h _)
    · exact le_rfl
  · exact le_rfl

theorem kernel_mono (b : Stage) : Mono (kernel b) := by
  cases b with
  | word B => exact wordKernel_mono B
  | pay cap p => exact payKernel_mono cap p

/-! ### Seed, cut 44 and entry -/

/-- The guard invoice of `i` survivors and `m` new contributors, from the merged invoice
`fees d m` of `d` specified survivors: choose the survivors. -/
def billOf (fees : ℕ → ℕ → ℚ≥0) (i m : ℕ) : ℚ≥0 :=
  ∑ d ∈ range (min i (4 - m) + 1), (i.choose d : ℕ) * fees d m

/-- The terminal vector: the guard, its new contributors paying at the guard position. -/
def guardSeed (bill : ℕ → ℕ → ℚ≥0) (p : ℚ≥0 × ℚ≥0) : Vec End ℚ≥0 := fun s =>
  if s.h ≤ 4 then bill s.k s.h * lin 1 p s.h s.h s.r else 0

/-- Cut 44: every minimal contributing subset pays at the cut; `fees d m` carries the divisor
`d ! * m !`.  A closed form, with no word. -/
def cut44 (fees : ℕ → ℕ → ℚ≥0) (p : ℚ≥0 × ℚ≥0) : Poly := fun h r =>
  if h ≤ 4 then (∑ d ∈ range (h + 1), fees d (h - d)) * lin 1 p h h r else 0

/-- Cut 36: the word 41..44 with the guard, then the word 37..40 with its paid center. -/
def chain36 (second first : WordBlock) : List Stage := [.word second, .word first]

/-- Cut 40: the word 41..44 with the guard, then the incoming centers paying at 40. -/
def chain40 (second : WordBlock) (cap : ℕ) (p : ℚ≥0 × ℚ≥0) : List Stage := [.word second, .pay cap p]

/-- The price reads the polynomial at no incoming center, against weights in the two degrees. -/
def entry (cap : ℕ) (w : ℕ → ℕ → ℚ≥0) (V : Vec End ℚ≥0) : ℚ≥0 :=
  EntryMixVia (range (cap + 1) ×ˢ range (cap + 1)) (fun t => (⟨0, t.1, t.2⟩ : End)) (fun t => w t.1 t.2) V

/-- **The row bound.**  A list of stored vectors that is valid block by block from the guard
dominates the exact fold under the entry weights. -/
theorem rowBound (bs : List Stage) (cap : ℕ) (w : ℕ → ℕ → ℚ≥0) {Seed Top : Vec End ℚ≥0}
    (r : Reach kernel bs Seed Top) : entry cap w (foldVal kernel bs Seed) ≤ entry cap w Top :=
  fold_bound_via kernel kernel_mono bs _ _ _ (fun _ _ => zero_le) r

#print axioms lin_sum
#print axioms kernel_mono
#print axioms rowBound

end Uniform2754.IncompleteEndFold
