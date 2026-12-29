/-!
Reference forms of the q-independent sieve tables of
docs/reduction/scripts/Uniform2754WorkerThreeEarlySieve.py, as plain recursions.

`arcs` is `sites()` sorted. `minList last1 prior1 zero` is `add(last, prior,
zero)` of `minimal()`: the list of the keys of all chains that continue a chain
whose last arc is `last` and whose arc before that ends at `prior`, one entry
per chain (Python's `Counter` as a multiset). Indices, ends and ages are shifted
by one so that Python's `-1` is `0`: `last1 = last + 1`, `prior1 = prior + 1`,
and in a key `(m, g, a1, z1, e)` the first and last ages are `a + 1`, `z + 1`.

`minimal` counts the keys of the root; `erasures` is the three-age recurrence of
`erasures(i)`. The fast dense form and its equality
with `minimal` are in `Uniform2752InteriorBandSieveMinimal`.
-/

namespace Uniform2752InteriorBandSieveRef

/-- An arc: left end, right end, age, position. -/
abbrev Arc := Nat × Nat × Nat × Nat

def width : Nat := 128

def arcKey (a : Arc) : Nat := ((a.1 * 256 + a.2.1) * 256 + a.2.2.1) * 256 + a.2.2.2

def insertArc (a : Arc) : List Arc → List Arc
  | [] => [a]
  | b :: bs => if arcKey a < arcKey b then a :: b :: bs else b :: insertArc a bs

/-- `sites()`, sorted: for depth `i < 6` and `x ≤ 2^i` the interval from
`max 0 ((2x-1)·2^(6-i))` to `min 128 ((2x+1)·2^(6-i))`. -/
def arcs : List Arc :=
  ((List.range 6).flatMap fun i => (List.range (2 ^ i + 1)).map fun x =>
    ((2 * x - 1) * 2 ^ (6 - i), min width ((2 * x + 1) * 2 ^ (6 - i)), i, x)).foldr insertArc []

def NA : Nat := 69

theorem arcs_length : arcs.length = NA := by decide +kernel

/-- The arcs are sorted by left end: a strictly smaller left end means a
smaller index. -/
theorem index_of_lo_lt : ∀ x < NA, ∀ y < NA,
    (arcs.getD x (0, 0, 0, 0)).1 < (arcs.getD y (0, 0, 0, 0)).1 → x < y := by decide +kernel

/-- Every arc lies in `[0, 128]`, is nonempty, and has age below 6. -/
theorem arc_bounds : ∀ j < NA, (arcs.getD j (0, 0, 0, 0)).1 < (arcs.getD j (0, 0, 0, 0)).2.1 ∧
    (arcs.getD j (0, 0, 0, 0)).2.1 ≤ width ∧ (arcs.getD j (0, 0, 0, 0)).2.2.1 < 6 := by decide +kernel

def arcAt (j : Nat) : Arc := arcs.getD j (0, 0, 0, 0)

def lo (j : Nat) : Nat := (arcAt j).1
def hi (j : Nat) : Nat := (arcAt j).2.1
def age (j : Nat) : Nat := (arcAt j).2.2.1

/-- The right end of the last arc (`0` at the root). -/
def hiOf (last1 : Nat) : Nat := if last1 = 0 then 0 else hi (last1 - 1)

/-- One more than the left end of the last arc (`0` at the root). -/
def loOf1 (last1 : Nat) : Nat := if last1 = 0 then 0 else lo (last1 - 1) + 1

/-- A key: size, total gap, first age plus one, last age plus one, least age. -/
abbrev Key := Nat × Nat × Nat × Nat × Nat

/-- The chain that stops: gap `128 - hi` after the last arc, its age as the last
age when it ends at 128, least age 2. -/
def baseKey (last1 : Nat) : Key :=
  (0, width - hiOf last1, 0, if last1 ≠ 0 ∧ hiOf last1 = width then age (last1 - 1) + 1 else 0, 2)

/-- Arc `j` may follow: it starts strictly past the last arc's start and the
prior end, ends after the last arc, and is not of age 0 once one was used. -/
def ok (last1 prior1 : Nat) (zero : Bool) (j : Nat) : Bool :=
  decide (last1 ≤ j) && decide (max (loOf1 last1) prior1 < lo j + 1) && decide (hiOf last1 < hi j) &&
    !(zero && age j == 0)

/-- Put arc `j` in front of a chain key. -/
def stepKey (last1 j : Nat) (x : Key) : Key :=
  (x.1 + 1, x.2.1 + (lo j - hiOf last1), if lo j = 0 then age j + 1 else 0, x.2.2.2.1, min x.2.2.2.2 (age j))

/-- `add(last, prior, zero)`, one key per chain. -/
def minList (last1 prior1 : Nat) (zero : Bool) : List Key :=
  baseKey last1 :: (List.range NA).attach.flatMap fun ⟨j, hj⟩ =>
    if h : ok last1 prior1 zero j = true then
      (minList (j + 1) (if last1 = 0 then 0 else hiOf last1 + 1) (zero || age j == 0)).map (stepKey last1 j)
    else []
termination_by NA + 1 - last1
decreasing_by
  have := List.mem_range.mp hj
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The recursive equation of `minList`. -/
theorem minList_eq (last1 prior1 : Nat) (zero : Bool) :
    minList last1 prior1 zero = baseKey last1 :: (List.range NA).flatMap fun j =>
      if ok last1 prior1 zero j = true then
        (minList (j + 1) (if last1 = 0 then 0 else hiOf last1 + 1) (zero || age j == 0)).map (stepKey last1 j)
      else [] := by
  rw [minList]
  congr 1

/-- `minimal()[(m, g, a, z, early)]`, with `a1 = a + 1`, `z1 = z + 1`. -/
def minimal (m g a1 z1 e : Nat) : Nat := (minList 0 0 false).count (m, g, a1, z1, e)

/-- `erasures(i)[d]`: the weight of the ordered choices of `i` erased ages
`3, 4, 5` (weights `15, 31, 63`) whose total length `2^(7-age)` summed and capped
at 128 is `d`. -/
def erasures : Nat → Nat → Nat
  | 0, d => if d = 0 then 1 else 0
  | i + 1, d => (List.range (width + 1)).foldl (fun acc d0 =>
      acc + [3, 4, 5].foldl (fun acc age =>
        if min width (d0 + 2 ^ (7 - age)) = d then acc + (2 ^ (age + 1) - 1) * erasures i d0 else acc) 0) 0

end Uniform2752InteriorBandSieveRef
