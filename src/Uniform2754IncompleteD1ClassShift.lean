import Uniform2754IncompleteD1ClassLanes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit shiftDigit digitNext)
set_option Elab.async false

theorem lanesShift {w x u : ℕ} {f : ℕ × ℕ → ℕ → ℕ}
    (ok : ClassLanes w x u f) (d : ℕ) :
    ClassLanes w (x <<< ((4*d)*w)) u
      (fun z a => if d ≤ a then f z (a-d) else 0) := by
  intro small
  obtain ⟨bound,read⟩ := ok small
  constructor
  · intro i
    rw [shiftDigit]
    split
    · exact bound _
    exact Nat.zero_le _
  intro z a
  dsimp only
  by_cases h : d ≤ a
  · rw [if_pos h,←read,classLane,classLane]
    apply sum_congr rfl
    intro j _
    rw [shiftDigit,if_pos (by omega : 4*d ≤ 4*a+j),
      show 4*a+j-4*d = 4*(a-d)+j by omega]
  rw [if_neg h,classLane]
  apply sum_eq_zero
  intro j hj
  have lt := mem_range.mp hj
  rw [shiftDigit,if_neg (by omega : ¬4*d ≤ 4*a+j)]
  simp

theorem lanesList {α : Type} (l : List α) (x u : α → ℕ) (f : α → ℕ × ℕ → ℕ → ℕ)
    {w : ℕ} (ok : ∀ v ∈ l, ClassLanes w (x v) (u v) (f v)) :
    ClassLanes w (l.map x).sum (l.map u).sum
      (fun z a => (l.map fun v => f v z a).sum) := by
  induction l with
  | nil => exact lanesZero w
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact lanesAdd (ok v (by simp)) (ih (fun j hj => ok j (by simp [hj])))

#print axioms lanesShift
#print axioms lanesList
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
