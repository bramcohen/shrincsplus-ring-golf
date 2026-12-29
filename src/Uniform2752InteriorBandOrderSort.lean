import Uniform2752InteriorBandOrderMerge

/-! Twenty levels sort all tariff lists with at most 2^20 entries. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

variable {X : Type}

theorem half_size (xs : List X) :
    2 * (halve xs).1.length ≤ xs.length + 1 ∧ 2 * (halve xs).2.length ≤ xs.length := by
  match xs with
  | [] => simp [halve]
  | [x] => simp [halve]
  | x :: y :: rest =>
    have h := half_size rest
    rw [halve]
    simp only [List.length_cons]
    omega

theorem sorted (key : X → ℕ) (fuel : ℕ) (xs : List X) (size : xs.length ≤ 2^fuel) :
    ordered key (msort (cmp key) fuel xs) := by
  induction fuel generalizing xs with
  | zero =>
    match xs with
    | [] => exact .nil
    | [x] => simp [ordered,msort]
    | _ :: _ :: _ => simp only [List.length_cons,pow_zero] at size;omega
  | succ f ih =>
    match xs with
    | [] => exact .nil
    | [x] => simp [ordered,msort]
    | x :: y :: rest =>
      let l := x :: y :: rest
      obtain ⟨a,b⟩ := half_size l
      change l.length ≤ 2^(f+1) at size
      rw [pow_succ] at size
      have len := (halve_perm l).length_eq
      rw [List.length_append] at len
      rw [msort]
      · refine merge_sorted key _ _ _ ?_ (ih (halve l).1 (by omega)) (ih (halve l).2 (by omega))
        rw [(sort_perm _ _ _).length_eq,(sort_perm _ _ _).length_eq]
        exact len.le
      all_goals simp

#print axioms sorted
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
