import Alias29TreeCoef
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
#print axioms ratio
end Alias29.U2754.Images
