import Alias29TreeGroups
import Rates
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Short2755.Windows
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

def raw (l g : ℕ) := 2 ^ (256 * grpCalls l g)
def modulus (l g : ℕ) := P_F ^ grpCoefs l g

theorem sizes (l g : ℕ) (hg : g < nGrps l) :
    1 ≤ grpLeaves l g ∧ grpLeaves l g ≤ 12 ∧ grpCalls l g ≤ 13 ∧ grpCoefs l g ≤ 25 := by
  unfold nGrps at hg
  unfold grpCalls grpCoefs grpLeaves
  omega

theorem ratio (l g : ℕ) (hg : g < nGrps l) :
    modulus l g * 2^127 ≤ raw l g := by
  have ⟨a,b,_⟩ := sizes l g hg
  unfold modulus raw grpCoefs grpCalls
  generalize grpLeaves l g = t at a b ⊢
  interval_cases t <;> decide +kernel

theorem scaled (n : ℕ) {d : ℚ} (hd : 0 ≤ d) :
    (1-n*d)*(1+d)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = (1-n*d)*(1+d)^n - (n+1)*d^2*(1+d)^n := by ring
      _ ≤ 1 := (sub_le_self _ (by positivity)).trans ih

theorem budget (m : ℕ) (hm : m ≤ 4*2^40) :
    (1+1/2^127:ℚ)^m ≤ biasFactor := by
  have t : (m:ℚ) ≤ 4*2^40 := by exact_mod_cast hm
  have h := scaled m (d:=1/2^127) (by positivity)
  have lower : (1-4*2^40*(1/2^127):ℚ) ≤ 1-m*(1/2^127) := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right t (by positivity)) _
  have a : (0:ℚ) < 1-4*2^40*(1/2^127) := by decide +kernel
  apply le_of_mul_le_mul_left _ a
  exact ((mul_le_mul_of_nonneg_right lower (by positivity)).trans h).trans (by decide +kernel)

#print axioms ratio
#print axioms budget
end Alias29.U2754.Images
