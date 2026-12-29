import Uniform2752InteriorBandTariff
import Mathlib

/-! The tariff sort preserves the input multiset, even at zero fuel. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

variable {X : Type} (cmp : X → X → Bool)

theorem halve_perm (xs : List X) :
    ((halve xs).1 ++ (halve xs).2).Perm xs := by
  match xs with
  | [] => exact .refl _
  | [x] => exact .refl _
  | x :: y :: rest =>
    have h := halve_perm rest
    rw [halve]
    exact List.Perm.cons x ((List.perm_middle).trans (List.Perm.cons y h))

theorem merge_perm (n : ℕ) (xs ys : List X) :
    (Uniform2752InteriorBandTariff.merge cmp n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      cases ys with
      | nil => simp [Uniform2752InteriorBandTariff.merge]
      | cons y ys =>
        rw [Uniform2752InteriorBandTariff.merge]
        split
        · exact List.Perm.cons x (ih _ _)
        exact (List.Perm.cons y (ih _ _)).trans List.perm_middle.symm

theorem sort_perm (n : ℕ) (xs : List X) : (msort cmp n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    match xs with
    | [] => exact .refl _
    | [x] => exact .refl _
    | x :: y :: rest =>
      rw [msort]
      exact (merge_perm _ _ _ _).trans (((ih _).append (ih _)).trans (halve_perm _))
      all_goals simp

#print axioms sort_perm
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
