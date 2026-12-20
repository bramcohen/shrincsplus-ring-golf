import Uniform2754IncompleteWaveStripMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
theorem stripBound {N m k : ℕ} (le : k ≤ m) (span : N * 2^k ≤ 2049) :
    stripPrice N m ≤ 1 / 2^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have small : ceiling (N*2^(k+j)) ≤ 2^j := by
    have h := Nat.mul_le_mul_right (2^j) span
    rw [pow_add,←Nat.mul_assoc]
    unfold ceiling
    omega
  unfold stripPrice
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show ceiling (N * 2^(k+j)) * 2^k ≤ 2^(k+j) by
    conv_rhs => rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right _ small)

theorem oneStrip {m : ℕ} (le : 9 ≤ m) : stripPrice 1 m ≤ 1/512 := by
  exact (stripBound (N:=1) le (by decide)).trans (by norm_num)

#print axioms stripBound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
