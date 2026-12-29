import Uniform2752InteriorBandAdjustRate
import Uniform2752InteriorBandWindowRate
import Uniform2752InteriorBandPriceSpec

/-! The single slot maximum controls all adjusted coordinates.
The positive floor also ensures the price numerator is nonzero. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
set_option autoImplicit false

theorem adjusted_len (K : Consts) (v : List ℕ) (len : v.length = 10) :
    (adjusted K v).length = 10 := by simp [adjusted,len]

theorem adjusted_cap (K : Consts) (v : List ℕ) (hu : K.u ≤ K.unit) (hv : vmax v ≤ K.unit)
    (i : ℕ) : ((adjusted K v).drop 2).getD i 0 ≤ K.unit := by
  have coord (j : ℕ) : v.getD j 0 ≤ K.unit := (get_le_vmax v j).trans hv
  by_cases lt : i < ((adjusted K v).drop 2).length
  · rw [List.getD_eq_getElem _ _ lt]
    have mem := List.mem_of_mem_drop (List.getElem_mem lt)
    generalize ((adjusted K v).drop 2)[i] = x at mem ⊢
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    refine max_le hu ?_
    rcases List.mem_append.mp hy with a|b
    · exact (le_vmax (List.mem_of_mem_take a)).trans hv
    rcases List.mem_cons.mp b with rfl|c
    · exact coord 9
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp c
    exact max_le (coord _) (coord _)
  simp only [List.getD,List.getElem?_eq_none (not_lt.mp lt)]
  exact Nat.zero_le _

theorem adjusted_pos (K : Consts) (v : List ℕ) (len : v.length = 10)
    (hu : 0 < K.u) (R : Uniform2752InteriorBandPrice.Consts) (w : 0 < R.weight)
    (d : 0 < R.unit) (T : Uniform2752InteriorBandPrice.Tariff) :
    0 < Fees.numerator R T (adjusted K v) := by
  unfold Fees.numerator
  rw [first_adjusted K v len 0 (by decide)]
  have a := hu.trans_le (le_max_left K.u (v.getD 0 0))
  positivity

#print axioms adjusted_cap
#print axioms adjusted_pos
end Uniform2752InteriorBandRates
