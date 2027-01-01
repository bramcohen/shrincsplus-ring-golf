import Uniform2752InteriorBandSieveShortFast

namespace Uniform2752FrontReach
open Uniform2752InteriorBandSieveShortFast Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveRef
set_option autoImplicit false

private theorem stop_le (xs : List Nat) (v : Nat) : xs.foldr min v ≤ v := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

private theorem choice_le (xs : List Nat) (v x : Nat) (h : x ∈ xs) :
    xs.foldr min v ≤ x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

private theorem relax (l p j : Nat) (z : Bool) (h : ok l p z j = true) :
    ok l 0 z j = true := by
  have hp : max (loOf1 l) p < lo j + 1 := by
    apply Classical.byContradiction
    intro bad
    simp [ok, bad] at h
  have hz : max (loOf1 l) 0 < lo j + 1 := by omega
  simpa only [ok, decide_eq_true hp, decide_eq_true hz] using h

def lower : Nat → Nat → Bool → Nat
  | 0, l, _ => width - hiOf l
  | d+1, l, z =>
    ((List.range NA).map fun j =>
      if ok l 0 z j then lo j - hiOf l + lower d (j+1) (z || age j == 0)
      else width - hiOf l).foldr min (width - hiOf l)

theorem lower_le (d l p : Nat) (z : Bool) (xs : List Nat)
    (hx : xs ∈ chains d l p z) :
    lower d l z ≤ gapFrom (hiOf l) xs := by
  induction d generalizing l p z xs with
  | zero =>
    simp only [chains, List.mem_singleton] at hx
    subst xs
    exact Nat.le_refl _
  | succ d ih =>
    rw [chains, List.mem_cons] at hx
    rw [lower]
    rcases hx with rfl | hx
    · exact stop_le _ _
    obtain ⟨j, hj, step⟩ := List.mem_flatMap.mp hx
    split at step
    · rename_i legal
      obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp step
      have child := ih _ _ _ _ hy
      rw [hiOf_succ] at child
      refine Nat.le_trans (choice_le _ _ _ (List.mem_map.mpr ⟨j, hj, rfl⟩)) ?_
      rw [if_pos (relax l p j z legal), gapFrom]
      exact Nat.add_le_add_left child _
    · contradiction

def generate : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, l, _, _, g => if g + (width - hiOf l) ≤ MAXG then [[]] else []
  | d+1, l, p, z, g => (if g + (width - hiOf l) ≤ MAXG then [[]] else []) ++
      (List.range NA).flatMap fun j =>
        if ok l p z j = true ∧
          g + (lo j - hiOf l) + lower d (j+1) (z || age j == 0) ≤ MAXG then
          (generate d (j+1) (childPrior1 l) (z || age j == 0)
            (g + (lo j - hiOf l))).map (j :: ·)
        else []

theorem generate_eq (d l p : Nat) (z : Bool) (g : Nat) :
    generate d l p z g = walk d l p z g := by
  induction d generalizing l p z g with
  | zero => rfl
  | succ d ih =>
    rw [generate, walk]
    apply congrArg (fun ys : List (List Nat) =>
      (if g + (width - hiOf l) ≤ MAXG then [[]] else []) ++ ys)
    apply congrArg (List.flatMap · (List.range NA))
    funext j
    rw [ih]
    split
    · rename_i h
      rw [if_pos (show ok l p z j = true ∧ g + (lo j - hiOf l) ≤ MAXG
        from ⟨h.1, by omega⟩)]
    · rename_i bad
      split
      · rename_i h
        symm
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨ys, hy, _⟩ := List.mem_map.mp hx
        rw [walk_eq] at hy
        have okPath := List.mem_filter.mp hy
        have cap := of_decide_eq_true okPath.2
        have loGap := lower_le _ _ _ _ _ okPath.1
        exact bad ⟨h.1, by omega⟩
      · rfl

theorem paths_eq : generate MAXM 0 0 false 0 = shortSets :=
  (generate_eq MAXM 0 0 false 0).trans shortFast_eq

#print axioms stop_le
#print axioms choice_le
#print axioms relax
#print axioms lower_le
#print axioms generate_eq
#print axioms paths_eq
end Uniform2752FrontReach
