import Uniform2754IncompleteWord
import Lean.ToExpr
/-!
The slot polynomials of the Incomplete suffix as functions, with no fold structure
(judeallred-f1, CH40b).  DRAFT, as `Uniform2754IncompleteSlots`, whose documentation applies.

These definitions were in `Uniform2754IncompleteSlots`; they are here, under the same names and in
the same namespace, so that the kernel evaluator of `solve` (`Uniform2754IncompleteSolveEval`) does
not import the block-fold library.  `Uniform2754IncompleteSlots` imports this file and adds the
penalty groups of the fold.
-/
namespace Uniform2754.IncompleteSlots

open Finset

/-- A polynomial by coefficients: names, reused names, early names. -/
abbrev SPoly := ℕ → ℕ → ℕ → ℚ≥0

def sone : SPoly := fun j l e => if j = 0 ∧ l = 0 ∧ e = 0 then 1 else 0
def szero : SPoly := fun _ _ _ => 0
def sadd (x y : SPoly) : SPoly := fun j l e => x j l e + y j l e
def smul (x y : SPoly) : SPoly := fun j l e =>
  ∑ j1 ∈ range (j + 1), ∑ l1 ∈ range (l + 1), ∑ e1 ∈ range (e + 1), x j1 l1 e1 * y (j - j1) (l - l1) (e - e1)

/-- A width class: width `w`, number of sites `n`, return fee numerator `r` (over 2048), early. -/
structure Weight where
  w : ℕ
  n : ℕ
  r : ℕ
  e : Bool
deriving DecidableEq, Repr, Lean.ToExpr

/-- `m` names in one class, `l` of them reused: `n^(m-l) (r/2048)^l / ((m-l)! l!)`. -/
def row (wt : Weight) (m : ℕ) : SPoly := fun j l e =>
  if j = m ∧ l ≤ m ∧ e = (if wt.e then m else 0) then
    (wt.n ^ (m - l) * wt.r ^ l : ℕ) / ((2 ^ (11 * l) * (m - l).factorial * l.factorial : ℕ) : ℚ≥0)
  else 0

/-- The fractional rule: every available site is charged `min(width, need) / need`. -/
def unit (ws : List Weight) (v : ℕ) : SPoly := fun j l e =>
  if j = 1 ∧ l ≤ 1 ∧ e ≤ 1 then
    (ws.map fun wt => if (if wt.e then 1 else 0) = e then
      (if l = 0 then (wt.n * min v wt.w : ℕ) / (v : ℚ≥0) else (wt.r * min v wt.w : ℕ) / ((2048 * v : ℕ) : ℚ≥0))
      else 0).sum
  else 0

/-- The selection score of a one-name polynomial. -/
def score (penalty : ℚ≥0) (u : SPoly) : ℚ≥0 :=
  u 1 0 0 * (17 / 1000) + u 1 0 1 * (11 / 1000) + (u 1 1 0 + u 1 1 1) * penalty

/-- The recursion over width classes, widest first: demand `v`, at most `L` names. -/
def solve (penalty : ℚ≥0) : List Weight → ℤ → ℕ → SPoly × ℚ≥0
  | [], v, _ => if v ≤ 0 then (sone, 1) else (szero, 0)
  | wt :: rest, v, L =>
    if v ≤ 0 then (sone, 1)
    else if (wt.w * L : ℤ) < v then (szero, 0)
    else
      let top := min L ((v + wt.w - 1) / wt.w).toNat
      let value : ℚ≥0 := wt.n * (if wt.e then 11 / 1000 else 17 / 1000) + wt.r / 2048 * penalty
      let full : SPoly := fun j l e =>
        ∑ m ∈ range (top + 1), smul (row wt m) (solve penalty rest (v - wt.w * m) (L - m)).1 j l e
      let f : ℚ≥0 := ∑ m ∈ range (top + 1), (solve penalty rest (v - wt.w * m) (L - m)).2 * value ^ m / m.factorial
      let u := unit (wt :: rest) v.toNat
      let c := score penalty u
      if c < min f 1 then (u, c) else if 1 < f then (sone, 1) else (full, f)

/-- The generation-zero witness of a slot: fresh, or reused at its return fee. -/
def early (inner : Bool) (t : ℕ) : SPoly := fun j l e =>
  if j = 1 ∧ e = 1 then
    if l = 0 then (if inner then 3 / 2 else 1)
    else if l = 1 then (if inner then 3 / 512 else 2⁻¹ ^ (9 - (t - 35)))
    else 0
  else 0

/-- The last generation kept, the demand, and the tail exponent of the return fee. -/
def shape (capf : ℕ → ℕ → ℕ → ℕ) (inner : Bool) (i t q p : ℕ) : ℕ × ℤ × ℤ :=
  if inner then
    (7, 256 - capf q (t + 10) 256 - 4 * q - (if i = 3 then 4 * p else 0), if t = 35 then 0 else -1)
  else
    let J := if t ≤ 34 then 8 else min 7 (9 - i + (if p ≤ 10 then 1 else 0) + (if p ≤ 5 then 1 else 0))
    let d := 512 / 2 ^ J
    (J, 512 - q * d - p * (2 ^ i - d : ℕ)
        - (if t ≤ 34 then ((capf q (t + 11) 1024 + 1) / 2 : ℕ) else if t = 35 then capf q 45 512 else 0),
      max (-1) ((t : ℤ) - 35))

/-- The width classes of a slot, widest first. -/
def classes (inner : Bool) (i J : ℕ) (tail : ℤ) : List Weight :=
  let s := if inner then 1 else 0
  (List.range (J + 1)).filterMap fun (j : ℕ) =>
    if 2 + s ≤ j then
      some ⟨1024 / 2 ^ j - 512 / 2 ^ J, 1 + 2 ^ (j - 1 - s), 3 * 2 ^ ((j : ℤ) + 1 + tail).toNat, decide (i + j ≤ 4)⟩
    else none

/-- The repair polynomial of a slot beyond its generation-zero witness; `none` when the slot is
granted (no demand, or a score of at least one). -/
def marks (capf : ℕ → ℕ → ℕ → ℕ) (penalty : ℚ≥0) (inner : Bool) (i t q p : ℕ) : Option SPoly :=
  let sh := shape capf inner i t q p
  if sh.2.1 ≤ 0 then none
  else
    let res := solve penalty (classes inner i sh.1 sh.2.2) sh.2.1 q
    if 1 ≤ res.2 then none else some res.1

/-- The polynomial of slot `i` (1 to 4) at date `t` with `p` names already in the word. -/
def slot (capf : ℕ → ℕ → ℕ → ℕ) (penalty : ℚ≥0) (mode : Bool) (i t q p : ℕ) : SPoly :=
  match marks capf penalty false i t q p with
  | none => sone
  | some rest =>
    if mode ∧ i < 4 then
      match marks capf penalty true i t q p with
      | none => sadd rest (early false t)
      | some inner => sadd rest (smul (early false t) (sadd inner (early true t)))
    else sadd rest (early false t)

/-- The polynomial of a set of failed slots, listed from the highest slot down: each slot sees the
names chosen by the slots before it in the list. -/
def maskPoly (S : ℕ → ℕ → SPoly) : List ℕ → ℕ → SPoly
  | [], _ => sone
  | i :: rest, a => fun j l e =>
    ∑ j1 ∈ range (j + 1), ∑ l1 ∈ range (l + 1), ∑ e1 ∈ range (e + 1),
      maskPoly S rest a j1 l1 e1 * S i (a + j1) (j - j1) (l - l1) (e - e1)

/-- The failed slots of a mask, highest first. -/
def slotsOf (m : ℕ) : List ℕ := ((List.range 4).filter fun i => m.testBit i).reverse

end Uniform2754.IncompleteSlots
