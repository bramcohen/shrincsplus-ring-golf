import RawTrial
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 5000

def center : ℚ := 285/1000
def correction (m : ℚ) :=
  (m^2/10^6 + (center-Alt131.c*2^127+d .equal)^2)/(4*d .equal)

theorem centeredG {I : Type} [Fintype I] (t : Tape I) {r : Raw} {x y : I → ℚ}
    (h : Moments t r x y) (bd : Flex.Bounds tightG r)
    (hp : Flex.payAll r ≤ 10704/10^6) :
    t.ev t.mx ≤ Alt131.c + (cost (target .equal tightG) .equal - Flex.budget tightG + 10599/10^6)/2^127 := by
  have hd := (repricing .equal).1
  have hpD : 0 < D .equal := by unfold D; positivity
  have u : (r.norm 0).m ≤ center := bd.mean.trans (by decide +kernel)
  have l : 0 ≤ (r.norm 0).m := bd.heavy.1.trans bd.heavy.2
  have hm : t.ev x ≤ center / 2^127 := by
    apply h.first.trans
    rw [le_div_iff₀ (by norm_num : (0:ℚ)<2^127),mul_sub,sub_mul]
    exact (sub_le_self _ bd.heavy.1).trans u
  have hs := majorize t.toLaw t.mx x y Alt131.c (D .equal) _ hpD hm h.cover
  have a : t.ev t.mx ≤ Alt131.c + (scatter r + (center / 2^127 - Alt131.c + D .equal)^2)/(4*D .equal) + extras r := by
    apply hs.trans
    have b := h.second
    field_simp
    linarith only [b]
  have identity :
      Alt131.c + (scatter r + (center / 2^127 - Alt131.c + D .equal)^2)/(4*D .equal) + extras r =
      Alt131.c + (Flex.payAll r + correction (r.norm 0).m + (r.norm 0).u + (r.norm 0).f)/2^127 := by
    unfold scatter extras Flex.payAll Shared.payAll correction
    simp only [Raw.norm,D]
    field_simp
    ring
  have monoC : correction (r.norm 0).m ≤ correction center := by
    exact div_le_div_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ l u 2) (by norm_num)) le_rfl) (by positivity)
  rw [identity] at a
  apply a.trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (add_le_add (add_le_add (add_le_add hp monoC) bd.high) bd.fire).trans
  decide +kernel
#print axioms centeredG
end
end Short2755.Primary.RootGame.Recover
