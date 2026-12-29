import Uniform2752InteriorBandGoodSplit
import Uniform2752InteriorBandFeeTerm
import Uniform2752InteriorBandMajorant

/-! The full empty-prescription marker charge is covered by the
fee accumulator of the computed tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandTariff Grid Parts Loop
set_option autoImplicit false

theorem good_polynomial (K : Consts) (q left : ℕ)
    (check : Words.complete K q left = true) : GoodTerms (polynomial K q left) := by
  have perm : (polynomial K q left).Perm (Words.raw K q left) :=
    resolve_perm _ (beq_iff_eq.mp check)
  exact fun t ht => good_raw K q left t (perm.mem_iff.mp ht)

theorem regular_of_good {xs : List ℕ} (h : Good xs) : regular xs := by
  intro b hb
  have hs := h.2.2 b hb
  simp at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem cast_sum (T : Terms) (g : Raw → ℕ) (d : ℚ) :
    (T.map fun t => (g t : ℚ) / d).sum = ((T.map g).sum : ℚ) / d := by
  induction T with
  | nil => simp
  | cons t T ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add,add_div]

theorem fee_bound (K : Consts) (q left : ℕ) (v : List ℕ)
    (pos : 0 < K.unit) (hu : 0 < K.weight) (check : Words.complete K q left = true) :
    charge K.weight (polynomial K q left) (price K.unit v) 0 ≤
      (sumFees v (tariff K q left) : ℚ) / (12*K.weight*K.unit^4) := by
  rw [fees_total,← cast_sum]
  apply majorant
  · intro t _
    positivity
  intro t ht _
  have good := good_polynomial K q left check t ht
  exact term_bound _ _ _ _ pos hu good.1 good.2.1 (regular_of_good good)

#print axioms fee_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
