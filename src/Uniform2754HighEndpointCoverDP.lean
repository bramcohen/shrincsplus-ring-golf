/-
The physical cover count, defined.

`Uniform2754HighEndpointCovers.lean` leaves one named obligation,
`MarkedRoleBound`, over an abstract `ArcCount`: that the coefficient table
bounds the minimal zero-gap covers the endpoint histories realise.  Being
abstract, it could not be attacked -- there was no Lean object to prove
anything *about*.

This file supplies that object.  `coverCount` is the `r = 0` slice of
`pack_complete.cpp`'s dynamic program, transcribed as a declarative sum over
chains of arcs rather than as the imperative sweep.  The slice is the right
one: in the generator, the marked-degree index `r` only ever receives `y * x`,
so at `r = 0` the weight `x = pow((1<<max(0,t+j-25))-1, e)` never enters and the
recurrence closes over the integers.  That is why
`Uniform2754HighEndpointMarkerExact.py` could replay the column exactly: 139
entries matched bit for bit below 2^53 and the remaining 89 agreed to double
rounding, with no mismatches.

What this buys.  `MarkedRoleBound` was "the table bounds the physical covers",
a statement about a C++ program.  With `coverCount` defined, it becomes a
statement about a Lean object, which greimela-73's CH26
(`Uniform2754WorkerCoverPackAll.lean`) proves on the whole table:
`EndCoverDP.Pack.dpAgrees_table c k (hc : c ≤ 2) (hk : k < 78) :
coverCount c k = coeff c k`, all 234 entries.  The consequences are drawn in
`Uniform2754HighEndpointCoverWired.lean`.

**Correction (e272f028 and earlier stated it wrongly).**  This file used to
state the obligation as an unbounded agreement, `∀ c k, coverCount c k =
coeff c k`.  That is false, so it was an unsatisfiable hypothesis and the three
theorems derived from it were vacuous.  The generator caps its arrays -- alias
steps only while `c < 2`, fresh steps only while `k < 77` -- and simply drops
chains that would exceed them; `countFrom` has no such cap.  A cover using only
the level-10 arcs in sequence, `0 → 1 → 3 → 5 → … → 2047 → 2048`, meets every
guard (each arc's left end `2x - 1` lies strictly right of the previous
departure `2x - 3`) and takes 1025 fresh steps, so `coverCount 0 1025 ≥ 1`
while `coeff 0 1025 = 0`.  The declarations have been removed; the bounded
statement above is the true one, and on the table's range the two counts agree
because `c` and `k` only increase along a chain, so the generator's truncation
never removes a chain from a lower `(c, k)`.

What this does *not* do.  Nothing here proves that the endpoint histories
realise exactly these chains; that is the modelling step, still open, and
`arcIndices`/`arcWeight` in `Covers.lean` are its fixed target.

No `sorry`.
-/
import Mathlib.Tactic
import Uniform2754HighEndpointCovers

namespace Uniform2754
namespace EndCoverDP

open Uniform2754.EndCovers

/-- An arc of `pack_complete.cpp`'s first loop: it covers `[a, b)`, sits at
level `j`, and carries alias weight `v`. -/
structure Arc where
  a : ℕ
  b : ℕ
  j : ℕ
  v : ℕ
deriving DecidableEq, Repr

/-- The arcs, exactly as the first loop builds them.  `(2 * x - 1)` is
truncated subtraction, which reproduces the `max(0, ...)` at `x = 0`. -/
def allArcs : List Arc :=
  (List.range 11).flatMap fun j =>
    (List.range (2 ^ j + 1)).map fun x =>
      { a := (2 * x - 1) * (1024 >>> j),
        b := min 2048 ((2 * x + 1) * (1024 >>> j)),
        j := j,
        v := arcWeight j x }

/-- The arcs usable at position `i`, i.e. `moves[i]`. -/
def arcsAt (i : ℕ) : List Arc :=
  allArcs.filter fun A => decide (A.a ≤ i ∧ i < A.b)

theorem arcsAt_mem_lt {i : ℕ} {A : Arc} (h : A ∈ arcsAt i) : i < A.b := by
  simp only [arcsAt, List.mem_filter, decide_eq_true_eq] at h
  exact h.2.2

theorem arcsAt_mem_le {i : ℕ} {A : Arc} (h : A ∈ arcsAt i) : A.a ≤ i := by
  simp only [arcsAt, List.mem_filter, decide_eq_true_eq] at h
  exact h.2.1

/-- The weighted number of minimal zero-gap covers of `[i, 2048)` that use
exactly `c` alias steps and `k` fresh steps, where the previous step departed
from `prev` (`none` for the initial `dp[0][-1]`).

Each step takes an arc containing the current position `i` and moves to its
right end, which is the generator's `dp[b][i]`.  The guard `prev < A.a` is the
generator's accumulation of the `dp[i]` entries whose key precedes `a`,
together with its `if (it == dp[i].begin()) continue;`: an arc is usable only
if the previous departure lies strictly left of this arc's left end, which is
what makes the cover minimal and gap-free.  Summing per chain is equivalent to
the generator's prefix sums over several predecessors, since every chain
carries exactly one.

A fresh step spends one `k`; an alias step spends one `c` and multiplies by the
arc's weight, and is available only where that weight is nonzero -- the
generator's `if (v && c < 2)`.

`fuel` bounds the number of steps.  Positions strictly increase
(`arcsAt_mem_lt`), so `fuel = 2048` can never bind; it is present only to make
the definition structurally total. -/
def countFrom : ℕ → Option ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | _ + 1, _, 2048, c, k => if c = 0 ∧ k = 0 then 1 else 0
  | fuel + 1, prev, i, c, k =>
      if 2048 ≤ i then (if c = 0 ∧ k = 0 then 1 else 0)
      else
        (arcsAt i).foldl (init := 0) fun acc A =>
          acc +
            (if prev.all (fun p => decide (p < A.a)) then
              (match k with
                | 0 => 0
                | k' + 1 => countFrom fuel (some i) A.b c k')
              + (match c with
                  | 0 => 0
                  | c' + 1 => if A.v = 0 then 0 else A.v * countFrom fuel (some i) A.b c' k)
             else 0)

/-- The count the generator reports: covers of the whole interval `[0, 2048)`
from the initial entry `dp[0][-1]`. -/
def coverCount (c k : ℕ) : ℕ := countFrom 2048 none 0 c k

/-- Out of range the table is zero.  `coverCount` is not (see the correction in
the module docstring), which is why the agreement is stated only on
`c ≤ 2, k < 78`. -/
theorem coeff_of_ge {c k : ℕ} (h : 78 ≤ k) : coeff c k = 0 := by
  simp [coeff, Nat.not_lt.mpr h]

#print axioms coeff_of_ge

end EndCoverDP
end Uniform2754
