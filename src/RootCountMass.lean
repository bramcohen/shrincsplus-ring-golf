import RootCountExp
namespace Short2755.Primary.RootGame.CountCert
open Windows Second
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2600
set_option exponentiation.threshold 100000
theorem interval {m s j Z Zm : ℕ} (hZ : 0 < Z) (hY : 0 < Zm) (hs : 0 < s)
  (he : m*s ≤ (m*s/Z+1)*Zm) {V : ℝ} (hl : Zm ≤ V) (hu : V ≤ Z) :
  ((s:ℝ)/V)^j * Real.exp (-((m:ℝ)*(s/V))) ≤
   max (((s:ℝ)/Z)^j * Real.exp (-((m:ℝ)*(s/Z))))
       (((s:ℝ)/Zm)^j * Real.exp (-((m:ℝ)*(s/Zm)))) := by
 have hY' : (0:ℝ) < Zm := by exact_mod_cast hY
 have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
 have hv := hY'.trans_le hl
 apply peak j (by positivity) (by positivity)
  (div_le_div_of_nonneg_left (by positivity) hv hu)
  (div_le_div_of_nonneg_left (by positivity) hY' hl)
 rcases Nat.lt_or_ge (m*s/Z) j with h | h
 · right
   rw [←mul_div_assoc, div_le_iff₀ hY']
   exact_mod_cast he.trans (Nat.mul_le_mul_right _ h)
 · left
   rw [←mul_div_assoc, le_div_iff₀ hZ']
   exact_mod_cast (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)
def prob (n : ℕ) (p : ℚ) (j : ℕ) : ℚ := n.choose j * p^j * (1-p)^(n-j)
end
end Short2755.Primary.RootGame.CountCert
