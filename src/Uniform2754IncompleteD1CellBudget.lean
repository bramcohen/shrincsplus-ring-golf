import Uniform2754IncompleteD1ByCount
import Uniform2754IncompleteD1Outer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
set_option exponentiation.threshold 4096

namespace Bill
variable {t q m : ℕ} (p : Bill t q m) (M : ℕ → ℚ≥0)

/-- The normalized total uses 192 moment bits, 156 quote bits and 96 marker bits. -/
theorem scaled (lo : 1 ≤ q) (W : ℚ≥0) {a r b : ℕ}
    (forest : _root_.Uniform2754.D1.Packed.Inputs M (W * 2^192) q (fun c => p.byCount M c * 2^252) (q-1) a r)
    (tail : p.areaTotal M * W * 2^444 ≤ b) :
    (∑ s ∈ range (gapLimit q (t+11)), p.atLength M (s+1)) * W * 2^444 ≤
      ((_root_.Uniform2754.D1.Packed.loop (q-1) a r _root_.Uniform2754.D1.Packed.zero + b : ℕ):ℚ≥0) := by
  rcases eq_or_lt_of_le (show (0:ℚ≥0) ≤ W from zero_le) with h | h
  · simp only [←h,mul_zero,zero_mul]
    exact zero_le
  have ok := _root_.Uniform2754.D1.Packed.checked lo forest
    (mul_pos h (by positivity))
  rw [splitTotal p M lo,add_mul,add_mul,Nat.cast_add]
  apply add_le_add _ tail
  rw [←sum_mul] at ok
  convert ok using 1
  ring

theorem fits (lo : 1 ≤ q) (W : ℚ≥0) {a r b target : ℕ}
    (forest : _root_.Uniform2754.D1.Packed.Inputs M (W * 2^192) q (fun c => p.byCount M c * 2^252) (q-1) a r)
    (tail : p.areaTotal M * W * 2^444 ≤ b)
    (budget : (_root_.Uniform2754.D1.Packed.loop (q-1) a r _root_.Uniform2754.D1.Packed.zero + b) * 10^8 ≤
      target * 2^444) :
    (∑ s ∈ range (gapLimit q (t+11)), p.atLength M (s+1)) * W ≤
      (target:ℚ≥0)/10^8 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ≥0) < 2^444)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (p.scaled M lo W forest tail) zero_le).trans ?_
  exact_mod_cast budget

#print axioms fits
end Bill
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
