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

/-- At fixed words the causal root schedule assigns a packet to at most one slot. -/
theorem ask_unique_slot {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (a b : Fin M.T) (q : Q)
    (ha : M.ask a words = some q) (hb : M.ask b words = some q) : a = b := by
  by_contra ne
  have neVal : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
  by_cases earlier : a.val < b.val
  · exact (M.always_fresh b words q hb).2 a earlier ha
  · have later : b.val < a.val := by omega
    exact (M.always_fresh a words q ha).2 b later hb

/-- Invert the fixed completed-word query schedule where it is defined. -/
def packetSlot {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (q : Q) : Option (Fin M.T) := by
  classical
  exact if h : ∃ j, M.ask j words = some q then some (Classical.choose h) else none

theorem packetSlot_at {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (j : Fin M.T) (q : Q)
    (asked : M.ask j words = some q) : packetSlot M words q = some j := by
  unfold packetSlot
  split_ifs with h
  · have chosen : M.ask (Classical.choose h) words = some q := Classical.choose_spec h
    have same := M.ask_unique_slot words (Classical.choose h) j q chosen asked
    rw [same]
  · exact (h ⟨j,asked⟩).elim

theorem packetSlot_some {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (j : Fin M.T) (q : Q)
    (mapped : packetSlot M words q = some j) : M.ask j words = some q := by
  unfold packetSlot at mapped
  split_ifs at mapped with h
  · have same : Classical.choose h = j := Option.some.inj mapped
    rw [← same]
    exact Classical.choose_spec h
  · cases mapped

theorem packetSlot_unique {Q V : Type} {i : Fin 4} (M : RootModel Q V i)
    (words : Fin M.T → Ans) (q r : Q) (j : Fin M.T)
    (hq : packetSlot M words q = some j)
    (hr : packetSlot M words r = some j) : q = r := by
  have first := M.packetSlot_some words j q hq
  have second := M.packetSlot_some words j r hr
  rw [first] at second
  exact Option.some.inj second

#print axioms ask_child_exhaust
#print axioms ask_unique_slot
#print axioms packetSlot_unique
end RootModel
end
end Uniform2752.GiveUp.LogRows.Orders
