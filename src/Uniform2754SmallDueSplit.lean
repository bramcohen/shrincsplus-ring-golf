import Alias29ContactsPairBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {f : Fin 4 → Bool} {g : H → Status} {m : Mask}

namespace Refined
def tag (m : Mask) (r : H → Choice) :=
  if m.Nonempty then if has r 2 then 2 else 3
  else if has r 2 then 1 else 0

def splitPrice (m : Mask) (p q : ℚ) (F : ℕ → ℚ) :=
  if m.Nonempty then q/4 * F 3 + (p-q)/8 * F 2 else q * F 0 + (p-q)/2 * F 1

theorem exactSplit {a : Labeling m H} (x : Choices g u b f (role a)) (F : ℕ → ℚ) :
    (∏ j, cost (g j) u b (defer (picked x) j) (picked x j)) * F (tag m (picked x)) =
      splitPrice m (mass g u b (picked x)) (narrow g u b (picked x)) F := by
  have p := productCoupon (picked x) g u b (onlyFour x)
  rw [narrowEq,tag,splitPrice,mass,←p]
  simp only [couponFactor,actualFour,Nat.cast_ofNat]
  split_ifs <;> ring

theorem recover (m : Mask) (p q : ℚ) (F : ℕ → ℚ) (h : F 3 = F 2) :
    splitPrice m p q F = blend m p q F := by
  unfold splitPrice blend
  rw [h]
  split <;> ring

theorem saving (m : Mask) (p q : ℚ) (F : ℕ → ℚ) (h : m.Nonempty) :
    blend m p q F - splitPrice m p q F = q/4 * (F 2 - F 3) := by
  simp only [splitPrice,blend,if_pos h]
  ring

#print axioms exactSplit
#print axioms saving
end Refined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
