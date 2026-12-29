import Uniform2752InteriorBandFlagRate
import Uniform2752InteriorBandIntervalKey

/-! The two adjacent dates in a weight class pay for all of its
markers. Class zero has just the last date. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Columns.Fanout
set_option autoImplicit false

variable (K : Consts) (v : List ℕ) (len : v.length = 10)
include len

theorem first_adjusted (i : ℕ) (hi : i < 2) :
    (adjusted K v).getD i 0 = max K.u (v.getD i 0) := by
  unfold adjusted
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [len]; omega),List.getElem_map,
    List.getElem_append_left (by simp [len,hi]),List.getElem_take,
    List.getD_eq_getElem v _ (by omega)]

theorem marker_adjusted (p : Key) (ok : Later.Grid.valid p) :
    v.getD (2+p.1.val) 0 ≤ ((adjusted K v).drop 2).getD (kind p).val 0 := by
  let g := fun i : ℕ => max (v.getD (8-i) 0) (v.getD (9-i) 0)
  let x := v.getD 9 0 :: (List.range 7).map g
  have size : x.length = 8 := by simp [x]
  have drop : (adjusted K v).drop 2 = x.map (max K.u) := by
    change (((v.take 2) ++ x).map (max K.u)).drop 2 = _
    rw [List.map_append,List.drop_left' (by simp [len])]
  rw [drop,List.getD_eq_getElem (x.map (max K.u)) _ (by simp [size]),List.getElem_map]
  refine le_trans ?_ (le_max_right _ _)
  have lo : (kind p).val = 7-p.1.val ∨ (kind p).val = 8-p.1.val := by
    unfold kind
    split
    · exact Or.inl rfl
    rename_i h
    have hp : p.1.val ≠ 0 := by
      intro e
      unfold Later.Grid.valid at ok
      simp [e] at ok h
      omega
    exact Or.inr (min_eq_right (by omega))
  generalize e : kind p = j at *
  cases j with
  | mk i hi =>
    cases i with
    | zero =>
      have a : 2+p.1.val = 9 := by dsimp at lo; omega
      rw [a]
      exact le_rfl
    | succ i =>
      change _ ≤ ((List.range 7).map g)[i]'(by simp; omega)
      rw [List.getElem_map,List.getElem_range]
      unfold g
      dsimp at lo
      rcases lo with eq|eq
      · rw [show 2+p.1.val = 8-i by omega]
        exact le_max_left _ _
      rw [show 2+p.1.val = 9-i by omega]
      exact le_max_right _ _

#print axioms marker_adjusted
end Uniform2752InteriorBandRates
