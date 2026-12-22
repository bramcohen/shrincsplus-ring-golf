import Uniform2754IncompleteD1Parcel
import Uniform2754IncompleteD1SurvivorField

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit Below)
open _root_.Uniform2754.D1.Fresh (survivorWord survivorField)
set_option Elab.async false

def survivorValue (w n k : ℕ) (z : ℕ → ℕ → ℚ) (x : ℕ) :=
  ∑ j ∈ range k, ∑ i ∈ range n, (digit w (j*n+i) x : ℚ) * z j i

theorem survivorValueEq {w n k b x : ℕ} (pad : k+b ≤ w) (src : Below w (2^b) x)
    (z : ℕ → ℕ → ℚ) :
    survivorValue w n k z (survivorWord w n k x) =
      ∑ j ∈ range k, (k.choose j : ℚ) * ∑ i ∈ range n, (digit w i x : ℚ) * z j i := by
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [survivorField pad src j i (mem_range.mp hi),if_pos (mem_range.mp hj),Nat.cast_mul,mul_assoc]

theorem survivorsPadded {w n k b x count : ℕ} (pad : k+b ≤ w) (src : Below w (2^b) x)
    (le : k ≤ count) (z : ℕ → ℕ → ℚ) :
    survivorValue w n count z (survivorWord w n k x) =
      ∑ j ∈ range k, (k.choose j : ℚ) * ∑ i ∈ range n, (digit w i x : ℚ) * z j i := by
  rw [←survivorValueEq pad src]
  symm
  apply sum_subset (range_mono le)
  intro j _ hj
  apply sum_eq_zero
  intro i hi
  rw [survivorField pad src j i (mem_range.mp hi),if_neg (mt mem_range.mpr hj),Nat.cast_zero,zero_mul]

#print axioms survivorsPadded
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
