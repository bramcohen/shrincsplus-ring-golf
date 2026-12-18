/-
The marked-role implication, stated explicitly.

`Uniform2754HighEndpointMarkers.lean` carries the coefficient table as exact
integers, and `Uniform2754HighEndpointPriceBound.py` shows that those
coefficients, the archived moments and the exact `EndDebit` targets put every
one of the 3261 projected endpoint cells inside its booked charge.  None of
that says the coefficients are *about* the physical histories.

`pack_complete.cpp` describes its output as "minimal zero-gap covers, by fresh
degree k, alias count c, and marked degree r", over the arc set its first loop
builds.  So the open obligation is that the table bounds the covers the
physical endpoint histories actually realize, and that the review's collapse
of a marked-role pair into a size dominates the true per-class cost.

This file states that obligation as a named proposition over an abstract count,
and derives the priced consequence from it.  Nothing here is proved about the
covers themselves: `ArcCount` is a parameter, not a definition of the physical
count, and `MarkedRoleBound` is the hypothesis to discharge.  The point is that
after this file the whole projected branch rests on exactly one named
assumption, which can be cited, located and attacked on its own.

No `sorry`.  The arc set below is transcribed from `pack_complete.cpp`'s first
loop so that a later formalisation has a fixed target to prove about.
-/
import Mathlib.Tactic
import Uniform2754HighEndpointMarkers

namespace Uniform2754
namespace EndCovers

open Uniform2754.EndMarker

/-- The alias weight `pack_complete.cpp` attaches to the arc at level `j`,
index `x`: zero below level 10 and for `d ≥ 512`, and otherwise
`1024 >>> (1 + (32 - clz d))`, with `d = min x (1024 - x)` and the `d = 0`
case taking the shift to be 1, exactly as the `d ? … : 0` guard does. -/
def arcWeight (j x : ℕ) : ℕ :=
  if j < 10 then 0
  else
    let d := min x (1024 - x)
    if 512 ≤ d then 0
    else 1024 >>> (if d = 0 then 1 else Nat.log2 d + 2)

/-- The arc at level `j`, index `x`: the half-open interval
`[max 0 ((2x-1)·w), min 2048 ((2x+1)·w))` with `w = 1024 >>> j`. -/
def arcLeft (j x : ℕ) : ℕ := (2 * x - 1) * (1024 >>> j)

def arcRight (j x : ℕ) : ℕ := min 2048 ((2 * x + 1) * (1024 >>> j))

/-- The arcs, as `pack_complete.cpp`'s first loop builds them: level `j < 11`,
index `x ≤ 2^j`. -/
def arcIndices : Finset (ℕ × ℕ) :=
  (Finset.range 11).biUnion fun j => (Finset.range (2 ^ j + 1)).image fun x => (j, x)

theorem arcWeight_of_lt_ten {j x : ℕ} (h : j < 10) : arcWeight j x = 0 := by
  simp [arcWeight, h]

theorem arcWeight_le : ∀ j x, arcWeight j x ≤ 1024 := by
  have key : ∀ s : ℕ, 1024 >>> s ≤ 1024 := by
    intro s
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  intro j x
  unfold arcWeight
  split
  · exact Nat.zero_le _
  · dsimp only
    split
    · exact Nat.zero_le _
    · exact key _

/-- An arc carries an alias mark exactly when its weight is nonzero, which by
`arcWeight_of_lt_ten` can only happen at level 10. -/
def Marked (j x : ℕ) : Prop := arcWeight j x ≠ 0

/-- The coefficient table on plain naturals, zero outside its range, which is
how `pack_complete.cpp` treats indices beyond `c ≤ 2` and `k ≤ 77`. -/
def coeff (c k : ℕ) : ℕ := if h : k < 78 then markCoeff c ⟨k, h⟩ else 0

/-- An abstract count of the minimal zero-gap covers a run realises, by alias
count `c` and fresh degree `k`.  A formalisation of `pack_complete.cpp` would
instantiate this; until then it is a parameter, so that no statement here
silently assumes what the DP computes. -/
abbrev ArcCount := ℕ → ℕ → ℕ

/-- **The marked-role implication.**  The coefficient table bounds the covers
realised at each `(c, k)`.  This is the obligation; it is not proved here. -/
def MarkedRoleBound (N : ArcCount) : Prop := ∀ c k, N c k ≤ coeff c k

/-- The review's per-class cost of a marked-role pair: the coefficient, halved
`c` times by 1024, doubled once the pair has reached size 11. -/
noncomputable def roleCost (N : ArcCount) (c k : ℕ) : ℚ :=
  (N c k : ℚ) * (markDouble c k : ℚ) / (1024 : ℚ) ^ c

noncomputable def tableCost (c k : ℕ) : ℚ :=
  (coeff c k : ℚ) * (markDouble c k : ℚ) / (1024 : ℚ) ^ c

theorem roleCost_nonneg (N : ArcCount) (c k : ℕ) : 0 ≤ roleCost N c k := by
  unfold roleCost
  positivity

/-- Under the obligation, the table's per-class cost dominates the realised
one, pair by pair. -/
theorem roleCost_le_tableCost {N : ArcCount} (h : MarkedRoleBound N) (c k : ℕ) :
    roleCost N c k ≤ tableCost c k := by
  unfold roleCost tableCost
  have hc : (0 : ℚ) < (1024 : ℚ) ^ c := by positivity
  rw [div_le_div_iff_of_pos_right hc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast h c k) (by positivity)

/-- The realised cost of a size, summed over the pairs the review collapses
into it. -/
noncomputable def sizeCost (N : ArcCount) (sz : ℕ) : ℚ :=
  ∑ p ∈ markClass sz, roleCost N p.1.val p.2.val

noncomputable def tableSizeCost (sz : ℕ) : ℚ :=
  ∑ p ∈ markClass sz, tableCost p.1.val p.2.val

/-- **The priced consequence.**  Under the obligation, the table's price of
every size dominates the realised one.  Everything the projected branch
certifies numerically hangs on this, and so on `MarkedRoleBound` alone. -/
theorem sizeCost_le {N : ArcCount} (h : MarkedRoleBound N) (sz : ℕ) :
    sizeCost N sz ≤ tableSizeCost sz :=
  Finset.sum_le_sum fun p _ => roleCost_le_tableCost h p.1.val p.2.val

/-- The same, summed over any set of sizes: the ledger direction. -/
theorem sizeCost_sum_le {N : ArcCount} (h : MarkedRoleBound N) (S : Finset ℕ) :
    ∑ sz ∈ S, sizeCost N sz ≤ ∑ sz ∈ S, tableSizeCost sz :=
  Finset.sum_le_sum fun sz _ => sizeCost_le h sz

/-- The obligation is monotone in the table, so sharpening a coefficient
downwards strengthens it rather than weakening it. -/
theorem MarkedRoleBound.mono {N M : ArcCount} (hNM : ∀ c k, N c k ≤ M c k)
    (h : MarkedRoleBound M) : MarkedRoleBound N :=
  fun c k => le_trans (hNM c k) (h c k)

end EndCovers
end Uniform2754
