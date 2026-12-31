import Uniform2754LateBlockFold

namespace Uniform2754.LateBlockFold
open Finset BlockFold

theorem pad_iff (P D pad cap : ℕ) (pos : 0 < D) :
    cdiv P D + pad ≤ cap ↔ pad ≤ cap ∧ P ≤ (cap-pad)*D := by
  have rounded : cdiv P D ≤ cap-pad ↔ P ≤ (cap-pad)*D := by
    unfold cdiv
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega
  rw [← rounded]
  omega

def numerator (bank : Bank) (B : Block) (F : Vec Window ℕ) (w : Window) :=
  ∑ a ∈ range (B.cut w + 1), ∑ e ∈ range (a+1),
    B.arrive w e (a-e) * B.factors w a * thin bank B F w e (a-e)

theorem late_iff (bank : Bank) (B : Block) (F : Vec Window ℕ)
    (w : Window) (cap : ℕ) (pos : 0 < B.den) :
    lateKernel bank B F w ≤ cap ↔
      B.pad ≤ cap ∧ numerator bank B F w ≤ (cap-B.pad)*B.den :=
  pad_iff (numerator bank B F w) B.den B.pad cap pos

#print axioms pad_iff
#print axioms late_iff

end Uniform2754.LateBlockFold
