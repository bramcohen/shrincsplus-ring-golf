import Uniform2752QuietExSum
import Uniform2752QuietCnt3
namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem exSum_cnt_false (N : ℕ → ℕ) (r : ℕ) (hr : r < 2049) :
  exSum false N r = cnt 2049 3 r * N (if r = 0 then 1024 else 1025) := by
 rw [exSum_false]
 by_cases h : r ≤ 2
 · rw [cnt_up_hit r h]
   have h3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
   rcases h3 with rfl | rfl | rfl <;> simp
 · rw [cnt_up_miss r (by omega) hr]
   have h0 : ¬ r = 0 := by omega
   have h1 : ¬ r = 1 := by omega
   have h2 : ¬ r = 2 := by omega
   simp [h0, h1, h2]
theorem exSum_cnt_true (N : ℕ → ℕ) (r : ℕ) (hr : r < 2049) :
  exSum true N r = cnt 2047 3 r * N (if r = 0 then 1025 else 1024) := by
 rw [exSum_true]
 by_cases h : r = 0 ∨ r = 2047 ∨ r = 2048
 · rw [cnt_dn_hit r h]
   rcases h with rfl | rfl | rfl <;> simp
 · rw [cnt_dn_miss r (by omega) (by omega)]
   have h0 : ¬ r = 0 := by omega
   have h1 : ¬ r = 2047 := by omega
   have h2 : ¬ r = 2048 := by omega
   simp [h0, h1, h2]
#print axioms exSum_cnt_false
#print axioms exSum_cnt_true
end Short2755.Primary.RootGame.Alias29.Reentry
