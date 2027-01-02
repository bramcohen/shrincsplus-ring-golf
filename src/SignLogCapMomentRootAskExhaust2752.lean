import SignLogCapMomentModelAskSlot2752

/-! Every nondraw root slot belongs to exactly one child query schedule. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open Alias29.Shortage (Ans)
set_option autoImplicit false
noncomputable section

namespace RootModel

theorem ask_child_exhaust {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (k : Fin M.T) :
    (∃ j : Fin M.left.T,
      k = M.eL j ∧ M.ask k words = M.left.ask j (words ∘ M.eL)) ∨
    (∃ j : Fin M.right.T,
      k = M.eR j ∧ M.ask k words = M.right.ask j (words ∘ M.eR)) := by
  have bound : k.val < M.left.T + M.right.T := k.isLt
  by_cases left : k.val < M.left.T
  · let j : Fin M.left.T := ⟨k.val,left⟩
    have eq : k = M.eL j := Fin.ext (by simp [j,RootModel.eL])
    left
    refine ⟨j,eq,?_⟩
    rw [eq]
    exact M.ask_at_left words j
  · let j : Fin M.right.T := ⟨k.val - M.left.T, by omega⟩
    have eq : k = M.eR j := Fin.ext (by simp [j,RootModel.eR]; omega)
    right
    refine ⟨j,eq,?_⟩
    rw [eq]
    exact M.ask_at_right words j

#print axioms ask_child_exhaust
end RootModel
end
end Uniform2752.GiveUp.LogRows.Orders
