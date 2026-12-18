import Uniform2754ChainRepairGapLoadWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
def halfMass (x a : ℕ) := x.descFactorial (2*a) * 24^a * 8^(x-2*a)

def allMass (x : ℕ) := halfMass x 0 + 2*halfMass x 1 + halfMass x 2

theorem halfBound : ∀ i : Fin 74,5*allMass i.val ≤ 6*16^i.val := by
  decide +kernel

theorem twoSides (x y : ℕ) (lo : 0 < x+y) (hi : x+y ≤ 73) :
    3*8^(x+y)+allMass x*allMass y ≤ 2*16^(x+y) := by
  by_cases e : x+y<3
  · have ex : x ≤ 2 := by omega
    have ey : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | decide +kernel
  have u := halfBound ⟨x,by omega⟩
  have v := halfBound ⟨y,by omega⟩
  dsimp only at u v
  have g := Nat.mul_le_mul u v
  have z : 8*8^(x+y) ≤ (16:ℕ)^(x+y) := by
    rw [show 16=2*8 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ 2^(x+y) from Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add (16:ℕ)] at z ⊢
  nlinarith only [z,g]
#print axioms twoSides
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
