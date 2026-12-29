import Uniform2752InteriorBandRatItem
import Uniform2752InteriorBandTransform

/-! The computed packed maximum bounds the rational charge of
an arbitrary nonempty prescription of up to four markers. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Grid Parts
open Uniform2752InteriorBandPrice (unpackMax)
set_option autoImplicit false

private theorem collect (K : Consts) (x j : List ℕ) (a : ℚ) (T : List Pair) :
    (T.map fun t => a * contribution K x j t).sum =
      a * ↑((Loop.bucket (keyOf j) (T.flatMap (entries K))).map (charge x)).sum := by
  induction T with
  | nil => simp [Loop.bucket]
  | cons t T ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [contribution,Loop.bucket,List.flatMap_cons,List.filter_append,
      List.map_append,List.sum_append,Nat.cast_add,mul_add]

theorem rational_column (K : Consts) (q c : ℕ) (v x J : List ℕ)
    (dvd : Divides K) (up : ∀ i, v.getD i 0 ≤ x.getD (K.groups.getD i 0) 0)
    (small : ∀ i, x.getD i 0 ≤ K.unit)
    (pd : 0 < K.unit) (pw : 0 < K.weight) (pm : 0 < K.common)
    (check : Words.complete K q c = true)
    (vj : regular J) (ne : J ≠ []) (cap : J.length ≤ 4) :
    Later.charge K.weight (polynomial K q c) (Fees.price K.unit v) (vector J) ≤
      ratio K v (J.map code) * unpackMax (column K q c (J.length-1)) x := by
  have good := Fees.good_polynomial K q c check
  refine le_trans (majorant _ _ _ _ (fun t => ratio K v (J.map code) *
    contribution K x (J.map code) t) ?_ ?_) ?_
  · intro t _
    unfold ratio
    positivity
  · intro t ht le
    have h := good t ht
    exact rational_bound K v x t J dvd up pd pw pm h.1 h.2.1 (Fees.regular_of_good h) vj ne le
  rw [collect]
  have h := column_bound K q c (fun t ht => (good t ht).1) (beq_iff_eq.mp check)
    (J.map code) (by simpa using List.length_pos_of_ne_nil ne) (by simpa using cap) x small
  rw [List.length_map] at h
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by unfold ratio; positivity)

#print axioms rational_column
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
