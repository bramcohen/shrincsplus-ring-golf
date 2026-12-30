import Uniform2752InteriorHistoryPolynomial

/-! The coefficient emitted by tailCell is exact at every admitted
nonzero survivor count when the divisibility test passes. -/
namespace Uniform2752InteriorBandCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def tailDiv (K : Consts) (T : TailIn) (forced c m : ℕ) :=
  16^(c+m+forced) * K.ratio^(c-T.k) * (2*K.b*K.u)^m * fact m

def tailNumerator (K : Consts) (T : TailIn) (forced c m h coeff : ℕ) :=
  K.mass / tailDiv K T forced c m * coeff * K.ratio^(h-T.l)

def forcedCount (T : TailIn) : ℕ := if T.force ≠ 0 then 1 else 0

def extraLimit (T : TailIn) : ℕ := if T.support ≠ 0 then 15 - forcedCount T else 1

theorem test_divides {K : Consts} {T : TailIn} {c m : ℕ} (checked : tailExact K T = true)
    (hc : c < min (T.before+1) 29) (hm : m < extraLimit T) (large : T.k ≤ c ∨ K.small ≤ m) :
    tailDiv K T (forcedCount T) c m ∣ K.mass := by
  change ((List.range (min (T.before+1) 29)).all fun a =>
    (List.range (extraLimit T)).all fun n =>
      !(T.k ≤ a ∨ K.small ≤ n) ||
        K.mass % tailDiv K T (forcedCount T) a n == 0) = true at checked
  have eq := List.all_eq_true.mp (List.all_eq_true.mp checked c (List.mem_range.mpr hc))
    m (List.mem_range.mpr hm)
  exact Nat.dvd_of_mod_eq_zero (by simpa [large] using eq)

theorem fact_eq (m : ℕ) : fact m = m.factorial := by
  induction m with
  | zero => rfl
  | succ n ih => rw [fact,Nat.factorial_succ,ih]

theorem tail_ratio {K : Consts} {T : TailIn} {f c m : ℕ}
    (pos : 0 < K.mass) (exactDiv : tailDiv K T f c m ∣ K.mass) (h coeff : ℕ) :
    (tailNumerator K T f c m h coeff : ℚ) / K.mass =
      (coeff : ℚ) * K.ratio^(h-T.l) / tailDiv K T f c m := by
  have den : 0 < tailDiv K T f c m  := by
    by_contra! bad
    have zero := Nat.eq_zero_of_le_zero bad
    rw [zero,zero_dvd_iff] at exactDiv
    exact pos.ne' exactDiv
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show tailNumerator K T f c m h coeff * tailDiv K T f c m =
      coeff * K.ratio^(h-T.l) * K.mass by
    unfold tailNumerator
    calc
      _ = coeff * K.ratio^(h-T.l) *
          (K.mass / tailDiv K T f c m * tailDiv K T f c m) := by ring
      _ = _ := by rw [Nat.div_mul_cancel exactDiv])

theorem cell_mem {K : Consts} {T : TailIn} {f c m h : ℕ} {v : List ℕ}
    (large : T.k ≤ c ∨ K.small ≤ m) (after : h ≤ T.after)
    (nonzero : v.getD h 0 ≠ 0) (hi : c+m+f-h ≤ T.hi) :
    (min c T.k,min h T.l,(if T.lo = 0 ∨ T.lo < c+m+f-h then 1 else 0),
      [(m,tailNumerator K T f c m h (v.getD h 0))]) ∈ tailCell K T f c m v := by
  have len : h < v.length := by
    by_contra! bad
    exact nonzero (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none bad])
  have take : h < (v.take (T.after+1)).length := by rw [List.length_take]; omega
  have atH : (v.take (T.after+1))[h]? = some (v.getD h 0) := by
    rw [List.getElem?_eq_getElem take,List.getElem_take,List.getD_eq_getElem _ _ len]
  rw [tailCell,if_pos large]
  refine List.mem_filterMap.mpr ⟨(v.getD h 0,h),?_,?_⟩
  · simpa [List.mem_zipIdx_iff_getElem?] using atH
  · exact if_pos ⟨nonzero,hi⟩

#print axioms test_divides
#print axioms fact_eq
#print axioms tail_ratio
#print axioms cell_mem
end
end Uniform2752InteriorBandCore
