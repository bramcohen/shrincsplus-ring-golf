import Uniform2754ChainRepairSixBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
def tick : ℕ := 2^64
def resolution := tick * 1024
def share (g t : ℕ) := if g≤t then tick else (t*tick+g-1)/g

theorem tickPos : 0<tick := by decide
theorem resolutionPos : 0<resolution := by decide

theorem overpay (g t : ℕ) :
    min 1 ((t:ℚ)/g) ≤ (share g t:ℚ)/tick := by
  have u : (0:ℚ)<tick := by exact_mod_cast tickPos
  unfold share
  split
  · rw [div_self (ne_of_gt u)]
    exact min_le_left _ _
  rename_i e
  have h : 0<g := by omega
  set a := t*tick+g-1
  have bound : t*tick ≤ (a/g)*g := by
    have y := Nat.mod_add_div a g
    have m := Nat.mod_lt a h
    rw [Nat.mul_comm (a/g) g]
    omega
  have l : (0:ℚ)<g := by exact_mod_cast h
  refine le_trans (min_le_right _ _) ?_
  rw [div_le_div_iff₀ l u]
  exact_mod_cast bound

theorem unitScaled (g t a : ℕ) :
    min 1 ((t:ℚ)/g) * (a/1024) ≤
      ((share g t * a:ℕ):ℚ)/resolution := by
  refine le_trans (mul_le_mul_of_nonneg_right (overpay g t) (show (0:ℚ)≤ a/1024 by positivity)) ?_
  rw [resolution,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
  norm_num
#print axioms unitScaled
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

