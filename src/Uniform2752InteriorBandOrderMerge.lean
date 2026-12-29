import Uniform2752InteriorBandSorting

/-! Merge preserves increasing order when its fuel covers both inputs. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

variable {X : Type} (key : X → ℕ)

def ordered (xs : List X) := xs.Pairwise fun a b => key a ≤ key b

def cmp (a b : X) := decide (key a ≤ key b)

theorem merge_sorted (fuel : ℕ) (xs ys : List X) (len : xs.length + ys.length ≤ fuel)
    (left : ordered key xs) (right : ordered key ys) :
    ordered key (Uniform2752InteriorBandTariff.merge (cmp key) fuel xs ys) := by
  induction fuel generalizing xs ys with
  | zero =>
    have a : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have b : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs ys
    exact .nil
  | succ fuel ih =>
    cases xs with
    | nil => exact right
    | cons x xs =>
      cases ys with
      | nil => exact left
      | cons y ys =>
        obtain ⟨hx,ox⟩ := List.pairwise_cons.mp left
        obtain ⟨hy,oy⟩ := List.pairwise_cons.mp right
        simp only [List.length_cons] at len
        rw [Uniform2752InteriorBandTariff.merge]
        split
        · rename_i xy
          have le : key x ≤ key y := of_decide_eq_true xy
          refine List.pairwise_cons.mpr ⟨?_,ih xs (y :: ys)
            (by simp only [List.length_cons];omega) ox (List.pairwise_cons.mpr ⟨hy,oy⟩)⟩
          intro z hz
          have h := (merge_perm (cmp key) fuel xs (y :: ys)).mem_iff.mp hz
          rcases List.mem_append.mp h with m|m
          · exact hx z m
          rcases List.mem_cons.mp m with rfl|m
          · exact le
          exact le.trans (hy z m)
        rename_i yx
        have le : key y ≤ key x := le_of_not_ge (fun h => yx (decide_eq_true h))
        refine List.pairwise_cons.mpr ⟨?_,ih (x :: xs) ys
          (by simp only [List.length_cons];omega) (List.pairwise_cons.mpr ⟨hx,ox⟩) oy⟩
        intro z hz
        have h := (merge_perm (cmp key) fuel (x :: xs) ys).mem_iff.mp hz
        rcases List.mem_append.mp h with m|m
        · rcases List.mem_cons.mp m with rfl|m
          · exact le
          exact le.trans (hx z m)
        exact hy z m

#print axioms merge_sorted
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
