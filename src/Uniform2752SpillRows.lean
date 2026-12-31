import Uniform2752LargeCut
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
def spillS (u q : ℕ) : ℚ :=
 (q.choose 34 : ℚ) / (u:ℚ)^34 + (q.choose 19 : ℚ) / (16 * (u:ℚ))^19 +
  10 * ((q.choose 13 : ℚ) / 2048^13) + 11 * ((q.choose 15 : ℚ) / 1024^15)
theorem spill_rows :
  ∑ k : Fin 3, ∑ q ∈ Icc 29 45, 2^20 * 10^6 * weightW k q * spillS (16 * 2^k.val) q ≤ 303597 := by
 unfold weightW
 decide +kernel
theorem spill_live :
  ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * spillS (16 * 2^k.val) (i+1) else 0) ≤ 303597 := by
 refine le_of_eq_of_le ?_ spill_rows
 apply sum_congr rfl
 intro k _
 rw [← sum_filter]
 have e : (range 98).filter (fun i => live k i ∧ i + 1 < 46) = Icc 28 44 := by
  ext i
  simp only [mem_Icc, live, edgeCut]
  fin_cases k <;> simp <;> omega
 have im : Icc 29 45 = (Icc 28 44).image (· + 1) := by decide
 rw [e, im, sum_image]
 intro a _ b _ h
 simp only at h
 omega
#print axioms spill_rows
#print axioms spill_live
end Short2755.Primary.RootGame.Alias29.Reentry
