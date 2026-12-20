import Uniform2754IncompleteWaveWidth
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
def grantEach (J : ℕ) := 512 / 2^J

def net (J j : ℕ) : ℕ :=
  if j ≤ J then 1024 / 2^j - grantEach J else 0

theorem grantLe {J : ℕ} (le : J ≤ 8) (h j : ℕ) :
    widthAt h j ≤ stretch h * (grantEach J + net J j) := by
  unfold net
  by_cases low : j ≤ J
  · rw [if_pos low]
    have eq : widthAt h j = stretch h * (1024 / 2^j) := by
      have b : j ≤ 8 := by omega
      unfold widthAt stretch
      split <;> interval_cases j <;> norm_num
    rw [eq]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [if_neg low,Nat.add_zero]
  have eq : widthAt h (J+1) = stretch h * grantEach J := by
    unfold widthAt stretch grantEach
    split <;> interval_cases J <;> norm_num
  rw [←eq]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : J+1 ≤ j))
    (by positivity)

#print axioms grantLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
