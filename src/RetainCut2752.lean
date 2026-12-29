import RetainTerminalLists2752

namespace RetainPacked2752.Cut
open Products Low
set_option autoImplicit false

def Clears (T : Tables) :=
  ∀ (b : Fin 2) (d : Fin 4) (m : Fin 16) (inc big : Bool),
    m.val.testBit d.val = true →
    bottom (T.front d m.val (pop (dueWord inc d m.val)) b.val big) = true

def Free (fee : Tariff) :=
  ∀ (b : Fin 2) (d : Fin 4) (m : Fin 16) (inc : Bool), m.val.testBit d.val = true →
    ∀ s p y h D, D ≤ b.val →
    fee d m.val (pop (dueWord inc d m.val)) b.val s p y h D = 0

theorem free_of_clears (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (ok : Clears T) : Free (hybrid q ledger T) := by
  intro b d m inc bit s p y h D hd
  have lt : D < 2 := by omega
  simp only [hybrid, if_pos lt, trimmed, ok b d m inc false bit, ok b d m inc true bit,
    and_self, and_true]

theorem pay_zero (n : Nat) : pay n 0 = 0 := by simp [pay]

theorem lane_zero (q : Nat) (fee : Tariff) (ok : Free fee) (w : State)
    (small : q-w.k < 2) (d : Fin 4) (s m : Nat) (inc : Bool)
    (hm : m < 16) (bit : m.testBit d.val = true) :
    lanePrice q fee d w s m (pop (dueWord inc d m)) = 0 := by
  have h := ok ⟨q-w.k,small⟩ d ⟨m,hm⟩ inc bit
  dsimp only at h
  unfold lanePrice
  dsimp only
  apply sum_zero
  intro p _
  apply sum_zero
  intro t _
  split
  · apply sum_zero
    intro D hD
    apply sum_zero
    intro k _
    have le : D ≤ q-w.k := by omega
    simp only [h _ _ _ _ D le, pay_zero, Nat.zero_add]
  · rfl

theorem row_zero (u q : Nat) (fee : Tariff) (ok : Free fee) (w : State)
    (E L : Nat) (small : q-(w.k+E+L) < 2) (d : Fin 4) (inc fst : Bool) :
    lastRow u q (lanePrice q fee) d inc fst w E L = 0 := by
  apply sum_zero
  intro s _
  apply sum_zero
  intro m hm
  unfold lastMask
  dsimp only
  split
  · rename_i bit
    split
    · rw [lane_zero q fee ok {w with k := w.k+E+L} small d s m inc hm bit, pay_zero]
    · rfl
  · rfl

end RetainPacked2752.Cut
