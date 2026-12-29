import Uniform2752InteriorBandGood

/-! Every split result has at most four weights, sorted from
the permitted alphabet. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem good_split (K : Consts) (q f left r : ℕ) (T : Terms) (Ks : List ℕ)
    (start : GoodTerms T) (good : Good Ks) (big : ∀ x ∈ Ks, r ≤ x)
    (level : r = 128 ∨ r = 64 ∨ r = 32) :
    GoodTerms (Uniform2752InteriorBandTariff.split K q f T Ks left r) := by
  induction f generalizing left r T Ks with
  | zero => exact start
  | succ f ih =>
    rw [Uniform2752InteriorBandTariff.split]
    split
    · exact good_cons good start
    split
    · exact good_leaf _ _ _ _ _ start good (fun x h => by have := big x h; omega)
    rename_i large
    refine fold_invariant (fun a : Terms × Bool => GoodTerms a.1) _ _ _ start ?_
    intro acc n hold hn
    split
    · exact hold
    have le := List.mem_range.mp hn
    have cap := good.1
    refine ih _ _ _ _ hold (good_append _ _ ?_ ?_ ?_ ?_ good) ?_ (by omega)
    · rw [List.length_replicate]
      omega
    · simp
    · intro x hx
      have := (List.mem_replicate.mp hx).2
      simp
      omega
    · intro x hx y hy
      rw [(List.mem_replicate.mp hx).2]
      exact big y hy
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · rw [(List.mem_replicate.mp h).2]
      omega
    have := big x h
    omega

theorem good_raw (K : Consts) (q left : ℕ) :
    GoodTerms (Uniform2752InteriorBandTariff.split K q 3 [] [] left 128) :=
  good_split K q _ _ _ _ _ (by simp [GoodTerms]) (by simp [Good]) (by simp) (by simp)

#print axioms good_raw
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
