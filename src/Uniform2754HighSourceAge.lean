import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
set_option maxHeartbeats 2500000

/-- The released interval starts at d L and has L sites.
The marker interval is closed from 1024+H-I through 1024+H. -/
def meets (d L I H : ℤ) :=
  ∃ x y : ℤ, d*L ≤ x ∧ x < d*L+L ∧ 1024+H-I ≤ y ∧ y ≤ 1024+H ∧
    x % 2049 = y % 2049

theorem shortOverlap {d L I H : ℤ} (lo : -4≤d) (hi : d≤4) (p : 0<L)
    (b : L≤512) (ip : 1≤I) (hp : 0≤H) (top : H+I≤L) (m : meets d L I H) :
    128 < L ∧ (d.natAbs≤2 → 256 < L) ∧ (d.natAbs≤1 → d=1 ∧ H<I ∧ 256 < L) := by
  obtain ⟨x,y,a,c,e,f,g⟩ := m
  have near : 1024-L ≤ y ∧ y < 1024+L := by omega
  have outside : x < L-1025 ∨ 1024-L ≤ x := by
    by_contra! t
    have w : (x+2049)%2049 = x%2049 := by omega
    omega
  have b₁ := mul_le_mul_of_nonneg_right lo p.le
  have b₂ := mul_le_mul_of_nonneg_right hi p.le
  refine ⟨by omega,?_,?_⟩
  · intro h
    have z := mul_le_mul_of_nonneg_right (show -2≤d by omega) p.le
    have w := mul_le_mul_of_nonneg_right (show d≤2 by omega) p.le
    omega
  intro h
  have z := mul_le_mul_of_nonneg_right (show -1≤d by omega) p.le
  have w := mul_le_mul_of_nonneg_right (show d≤1 by omega) p.le
  have r : x = y := by omega
  have dd : d=1 := by
    by_contra t
    have q := mul_le_mul_of_nonneg_right (show d≤0 by omega) p.le
    omega
  omega

def release (a j h : ℕ) (d : ℤ) :=
  meets d (2^(a+j)) (2^j) ((h:ℤ)*2^j)

theorem releaseAge {a j h : ℕ} {d : ℤ} (lo : -4≤d) (hi : d≤4)
    (small : a+j≤9) (suffix : h<2^a) (last : 0<a → 0<h) (m : release a j h d) :
    8≤a+j ∧ (d.natAbs≤2 → 9≤a+j) ∧ (d.natAbs≤1 → d=1 ∧ a=0 ∧ j=9) := by
  have top : (h:ℤ)*2^j + 2^j ≤ 2^(a+j) := by
    rw [pow_add,←add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.succ_le_of_lt suffix
  have bd (r : ℕ) (u : a+j≤r) : (2:ℤ)^(a+j) ≤ 2^r := pow_le_pow_right₀ (by norm_num) u
  obtain ⟨f,g,v⟩ := shortOverlap lo hi (by positivity) (bd 9 small) (one_le_pow₀ (by norm_num))
    (by positivity) top m
  have u (h₂ : d.natAbs ≤ 2) : 9 ≤ a+j := by
    by_contra! z
    have t := bd 8 (by omega)
    have w := g h₂
    norm_num at t
    omega
  refine ⟨?_,u,?_⟩
  · by_contra! z
    have t := bd 7 (by omega)
    norm_num at t
    omega
  intro h₁
  obtain ⟨dd,low,_⟩ := v h₁
  have e := u (by omega)
  have zero : a=0 := by
    by_contra z
    have r := mul_le_mul_of_nonneg_right (show (1:ℤ)≤h by exact_mod_cast last (by omega)) (show (0:ℤ)≤2^j by positivity)
    omega
  exact ⟨dd,zero,by omega⟩
#print axioms releaseAge
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
