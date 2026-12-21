import Uniform2754HighSourceDegree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2300000

def scale (r : ℚ) (P : Grid) : Grid := fun h d i j => r*P h d i j

theorem scaledValue (a : ℚ) (P : Grid) (x : Grant) (lag r f d : ℕ) :
    value (scale a P) x lag r f d = a * value P x lag r f d := by
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  unfold term scale
  ring

def mantissa (u v : ℕ) := (u+v-1)/v*v

theorem roundUp {u v : ℕ} (pos : 0<v) (sig : 4096*v ≤ u) :
    u ≤ mantissa u v ∧ 4096*mantissa u v ≤ 4097*u := by
  unfold mantissa
  have b := Nat.mod_add_div (u+v-1) v
  have m := Nat.mod_lt (u+v-1) pos
  rw [mul_comm v] at b
  omega

def factor13 : ℚ := 4097/4096
def transfer : ℚ := (100001/100000)*(1+1/2^14)*(1+1/2^22)

theorem roundingRoom :
    factor13^3*transfer ≤ (1025:ℚ)/1024 := by
  unfold factor13 transfer; decide +kernel

theorem scaleRoom {p q u : ℚ} (source : p ≤ factor13^3 * q)
    (leaf : q ≤ transfer * u) (positive : 0≤u) :
    p ≤ (1025:ℚ)/1024 * u := by
  have a : 0≤factor13 := by unfold factor13; decide +kernel
  refine source.trans ((mul_le_mul_of_nonneg_left leaf (pow_nonneg a 3)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right roundingRoom positive
#print axioms roundUp
#print axioms scaleRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
