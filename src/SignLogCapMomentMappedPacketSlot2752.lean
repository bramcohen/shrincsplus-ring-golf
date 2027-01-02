import SignLogCapMomentRootAskExhaust2752

/-! Invert an injectively encoded completed root-model packet schedule. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open Alias29.Shortage (Ans)
set_option autoImplicit false
noncomputable section

namespace RootModel

theorem mapped_ask_unique_slot {Q P V : Type} {i : Fin 4}
    (M : RootModel Q V i) (packet : Q ↪ P) (words : Fin M.T → Ans)
    (a b : Fin M.T) (q : P)
    (ha : (M.ask a words).map packet = some q)
    (hb : (M.ask b words).map packet = some q) : a = b := by
  cases first : M.ask a words with
  | none => simp [first] at ha
  | some x =>
    cases second : M.ask b words with
    | none => simp [second] at hb
    | some y =>
      have px : packet x = q := by simpa [first] using ha
      have py : packet y = q := by simpa [second] using hb
      have xy : x = y := packet.injective (px.trans py.symm)
      subst y
      exact M.ask_unique_slot words a b x first second

def mappedPacketSlot {Q P V : Type} {i : Fin 4}
    (M : RootModel Q V i) (packet : Q ↪ P)
    (words : Fin M.T → Ans) (q : P) : Option (Fin M.T) := by
  classical
  exact if hit : ∃ j, (M.ask j words).map packet = some q then
    some (Classical.choose hit) else none

theorem mappedPacketSlot_at {Q P V : Type} {i : Fin 4}
    (M : RootModel Q V i) (packet : Q ↪ P)
    (words : Fin M.T → Ans) (j : Fin M.T) (q : P)
    (asked : (M.ask j words).map packet = some q) :
    M.mappedPacketSlot packet words q = some j := by
  unfold mappedPacketSlot
  split_ifs with hit
  · have chosen : (M.ask (Classical.choose hit) words).map packet = some q :=
      Classical.choose_spec hit
    have same := M.mapped_ask_unique_slot packet words (Classical.choose hit) j q chosen asked
    rw [same]
  · exact (hit ⟨j,asked⟩).elim

theorem mappedPacketSlot_some {Q P V : Type} {i : Fin 4}
    (M : RootModel Q V i) (packet : Q ↪ P)
    (words : Fin M.T → Ans) (j : Fin M.T) (q : P)
    (mapped : M.mappedPacketSlot packet words q = some j) :
    (M.ask j words).map packet = some q := by
  unfold mappedPacketSlot at mapped
  split_ifs at mapped with hit
  · have same : Classical.choose hit = j := Option.some.inj mapped
    rw [← same]
    exact Classical.choose_spec hit
  · cases mapped

theorem mappedPacketSlot_unique {Q P V : Type} {i : Fin 4}
    (M : RootModel Q V i) (packet : Q ↪ P)
    (words : Fin M.T → Ans) (q r : P) (j : Fin M.T)
    (hq : M.mappedPacketSlot packet words q = some j)
    (hr : M.mappedPacketSlot packet words r = some j) : q = r := by
  have first := M.mappedPacketSlot_some packet words j q hq
  have second := M.mappedPacketSlot_some packet words j r hr
  rw [first] at second
  exact Option.some.inj second

#print axioms mapped_ask_unique_slot
#print axioms mappedPacketSlot_unique
end RootModel
end
end Uniform2752.GiveUp.LogRows.Orders
