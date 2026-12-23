import Uniform2754IncompleteD1YoungSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def drawList (next d w e : ℕ) (p same : Bool) (near far inner outer : ℕ) :=
  [Move.mk next false 1 p .skip (w*(near+far)) (d+49) true,
   Move.mk next false 1 true .leave (w*far) (d+48+e) true,
   Move.mk (next+1) false 1 p .join (w*near) (d+49) true] ++
    if same then [Move.mk next true 2 p .skip (w*inner*outer) (d+96) true] else []

theorem drawListScale (next d w e n : ℕ) (p same : Bool) (near far inner outer : ℕ) :
    (drawList next d w e p same near far inner outer).map (restoreSlots n) =
      drawList next d w e p same (n*near) (n*far) (n*inner) ((n-1)*outer) := by
  have pair : n.descFactorial 2 * (w*inner*outer) = w*(n*inner)*((n-1)*outer) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one]
    ac_rfl
  cases same <;> simp only [drawList,List.map_append,List.map_cons,List.map_nil,
    Bool.false_eq_true,if_false,if_true,restoreSlots,Nat.descFactorial_one,pair,
    ←Nat.mul_add,Nat.mul_left_comm n w]

theorem drawListZero (next d w e : ℕ) (p same : Bool) (outer : ℕ) (f : Move → ℚ) :
    ((drawList next d w e p same 0 0 0 outer).map (takeFee f)).sum = 0 := by
  cases same <;> simp [drawList,takeFee]

theorem drawListOne (next d w e : ℕ) (p same : Bool) (near far inner : ℕ) (f : Move → ℚ) :
    ((drawList next d w e p same near far inner 0).map (takeFee f)).sum =
      ((drawList next d w e p false near far inner 0).map (takeFee f)).sum := by
  cases same <;> simp [drawList,takeFee]

#print axioms drawListScale
#print axioms drawListOne
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
