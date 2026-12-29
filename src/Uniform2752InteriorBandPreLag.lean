import Uniform2752InteriorBandReadLag
import Uniform2752InteriorBandZeroRate

/-! All marker rows used by a short path vanish if the destination
precedes the reach of the first marker. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

theorem zero_marker (i : Fin 8) : zero10.getD (2+i.val) 0 = 0 := by
  fin_cases i <;> rfl

theorem Cert.no_early_marker {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} (h : Cert K P I v) (s m b f : ℕ) (z : Bool) (n : ℕ)
    (lo : 10 ≤ n) (hi : n < 14) (pre : s < n ∨ s < I.j+10) (i : Fin 8) :
    ((incoming (v.take m) s b f z).getD (n-9) []).getD (2+i.val) 0 = 0 := by
  rw [incoming_lag _ _ _ _ _ _ (by split <;> omega) (by omega),lag]
  split
  · exact zero_marker i
  by_cases ht : s-n < 36
  · by_cases hm : s-n < m
    · by_cases flag : enabled b f (s-n)
      · rw [take_active ht hm flag]
        exact h.pre_zero ht (by omega) i
      unfold enabled at flag
      push Not at flag
      simp only [take,if_neg (show ¬ s-n > 35 by omega),if_pos flag]
      exact zero_marker i
    unfold take
    dsimp only
    split
    · exact zero_marker i
    split
    · exact zero_marker i
    have e : (v.take m).getD (s-n) zero10 = zero10 := by
      rw [List.getD,List.getElem?_eq_none (by rw [List.length_take]; omega)]
      rfl
    rw [e]
    exact zero_marker i
  simp only [take,if_pos (show s-n > 35 by omega)]
  exact zero_marker i

#print axioms Cert.no_early_marker
end Uniform2752InteriorBandRates
