import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Any two root kids are at chain distance `0` or `2` (judeallred-f1).  DRAFT, type-checked only against a local stub of
OrdChainCoord and its imports (`Site`, `step`, `kids`, `cc` as upstream; the proofs use `cc z` only as a value), not built in
the chain.  No `sorry`.  Additive, new names.
Imports OrdChainCoord (`cc`, and `kids` through its imports) only.

The root kids sit at `cc = r + 2, r + 4` (worst) or `r + 4, r + 6` (hill): in both shapes at `a` or `a + 2` for one chain
value `a`.  So two root kids are at chain distance `0` or `2`, never `1`:

* `rootKid_pair` : if every site of `rootKid` has `cc z = a` or `cc z = a + 2`, then any `z`, `z'` in `rootKid` have
  `cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2`.  `rootKid_pair_worst`, `rootKid_pair_hill` : the two shapes.
* `rootKid_doubled_pair` (`_worst`, `_hill`) : the same over `rootKid ∩ kids S`, which is the pairwise conjunct of `Stage2`
  (OrdLineSliceK4) verbatim, for every `S`.
* `rootKid_not_adjacent` (`_worst`, `_hill`) : no root kid is at chain distance `1` from a root kid,
  `cc z ≠ cc z' + 1 ∧ cc z ≠ cc z' - 1` (the shape of the isolation conjunct of `Stage2`, with both sites in `rootKid`).

Pure `ZMod 2049`: the differences are `0`, `2`, `-2`, and `1`, `-1`, `3`, `-3` are not `0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- Two sites at `a` or `a + 2` are at chain distance `0` or `2`. -/
theorem pair_of_two_values {a u v : ZMod 2049} (hu : u = a ∨ u = a + 2) (hv : v = a ∨ v = a + 2) :
    u = v ∨ v = u + 2 ∨ u = v + 2 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

/-- Two sites at `a` or `a + 2` are not at chain distance `1`. -/
theorem not_adjacent_of_two_values {a u v : ZMod 2049} (hu : u = a ∨ u = a + 2) (hv : v = a ∨ v = a + 2) :
    u ≠ v + 1 ∧ u ≠ v - 1 := by
  have h1 : (0 : ZMod 2049) ≠ 1 := by decide
  have h2 : (0 : ZMod 2049) ≠ -1 := by decide
  have h3 : (0 : ZMod 2049) ≠ 3 := by decide
  have h4 : (0 : ZMod 2049) ≠ -3 := by decide
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨fun e => h1 (by linear_combination e), fun e => h2 (by linear_combination e)⟩
  · exact ⟨fun e => h3 (by linear_combination e), fun e => h1 (by linear_combination e)⟩
  · exact ⟨fun e => h2 (by linear_combination e), fun e => h4 (by linear_combination e)⟩
  · exact ⟨fun e => h1 (by linear_combination e), fun e => h2 (by linear_combination e)⟩

/-- Root kids at `a` or `a + 2`: any two are at chain distance `0` or `2`. -/
theorem rootKid_pair (rootKid : Finset Site) (a : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = a ∨ cc z = a + 2) :
    ∀ z ∈ rootKid, ∀ z' ∈ rootKid, cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2 :=
  fun z hz z' hz' => pair_of_two_values (hroot z hz) (hroot z' hz')

/-- The pairwise conjunct of `Stage2` (OrdLineSliceK4): the doubled root kids are pairwise at chain distance `0` or `2`. -/
theorem rootKid_doubled_pair (rootKid S : Finset Site) (a : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = a ∨ cc z = a + 2) :
    ∀ r ∈ rootKid ∩ kids S, ∀ r' ∈ rootKid ∩ kids S, cc r = cc r' ∨ cc r' = cc r + 2 ∨ cc r = cc r' + 2 :=
  fun z hz z' hz' => rootKid_pair rootKid a hroot z (Finset.mem_inter.1 hz).1 z' (Finset.mem_inter.1 hz').1

/-- Root kids at `a` or `a + 2`: no root kid is at chain distance `1` from a root kid. -/
theorem rootKid_not_adjacent (rootKid : Finset Site) (a : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = a ∨ cc z = a + 2) :
    ∀ r ∈ rootKid, ∀ z ∈ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1 :=
  fun r hr z hz => not_adjacent_of_two_values (hroot z hz) (hroot r hr)

/-- The hill values `r + 4`, `r + 6` as `a`, `a + 2` with `a = r + 4`. -/
theorem hill_values {r v : ZMod 2049} (h : v = r + 4 ∨ v = r + 6) : v = r + 4 ∨ v = r + 4 + 2 :=
  h.imp_right fun e => by rw [e]; ring

/-- The worst values `r + 2`, `r + 4` as `a`, `a + 2` with `a = r + 2`. -/
theorem worst_values {r v : ZMod 2049} (h : v = r + 2 ∨ v = r + 4) : v = r + 2 ∨ v = r + 2 + 2 :=
  h.imp_right fun e => by rw [e]; ring

/-- The worst shape: root kids at `r + 2`, `r + 4`. -/
theorem rootKid_pair_worst (rootKid : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4) :
    ∀ z ∈ rootKid, ∀ z' ∈ rootKid, cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2 :=
  rootKid_pair rootKid (r + 2) fun z hz => worst_values (hroot z hz)

/-- The hill shape: root kids at `r + 4`, `r + 6`. -/
theorem rootKid_pair_hill (rootKid : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 4 ∨ cc z = r + 6) :
    ∀ z ∈ rootKid, ∀ z' ∈ rootKid, cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2 :=
  rootKid_pair rootKid (r + 4) fun z hz => hill_values (hroot z hz)

/-- The pairwise conjunct of `Stage2` for the worst shape. -/
theorem rootKid_doubled_pair_worst (rootKid S : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4) :
    ∀ z ∈ rootKid ∩ kids S, ∀ z' ∈ rootKid ∩ kids S, cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2 :=
  rootKid_doubled_pair rootKid S (r + 2) fun z hz => worst_values (hroot z hz)

/-- The pairwise conjunct of `Stage2` for the hill shape. -/
theorem rootKid_doubled_pair_hill (rootKid S : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 4 ∨ cc z = r + 6) :
    ∀ z ∈ rootKid ∩ kids S, ∀ z' ∈ rootKid ∩ kids S, cc z = cc z' ∨ cc z' = cc z + 2 ∨ cc z = cc z' + 2 :=
  rootKid_doubled_pair rootKid S (r + 4) fun z hz => hill_values (hroot z hz)

/-- The worst shape: no root kid at chain distance `1` from a root kid. -/
theorem rootKid_not_adjacent_worst (rootKid : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 2 ∨ cc z = r + 4) :
    ∀ z' ∈ rootKid, ∀ z ∈ rootKid, cc z ≠ cc z' + 1 ∧ cc z ≠ cc z' - 1 :=
  rootKid_not_adjacent rootKid (r + 2) fun z hz => worst_values (hroot z hz)

/-- The hill shape: no root kid at chain distance `1` from a root kid. -/
theorem rootKid_not_adjacent_hill (rootKid : Finset Site) (r : ZMod 2049)
    (hroot : ∀ z ∈ rootKid, cc z = r + 4 ∨ cc z = r + 6) :
    ∀ z' ∈ rootKid, ∀ z ∈ rootKid, cc z ≠ cc z' + 1 ∧ cc z ≠ cc z' - 1 :=
  rootKid_not_adjacent rootKid (r + 4) fun z hz => hill_values (hroot z hz)

#print axioms rootKid_pair
#print axioms rootKid_doubled_pair
#print axioms rootKid_not_adjacent
#print axioms rootKid_pair_worst
#print axioms rootKid_pair_hill
#print axioms rootKid_doubled_pair_worst
#print axioms rootKid_doubled_pair_hill
#print axioms rootKid_not_adjacent_worst
#print axioms rootKid_not_adjacent_hill

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
