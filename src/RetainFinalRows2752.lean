import RetainFinalTriangle2752

namespace RetainPacked2752.FloorLane
set_option autoImplicit false

def minDegree (q : Nat) := if 6 ≤ q ∧ q ≤ 19 then (if q ≤ 7 then 2 else 1) else 0

theorem pop_le (v : Nat) : pop v ≤ 4 := by
  have h (i : Nat) : (v.testBit i).toNat ≤ 1 := by cases v.testBit i <;> decide
  unfold pop
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

theorem small_cut {q b : Nat} (small : b < minDegree q) (d : Fin 4) (m v : Nat) :
    b < cut q (pop v) b m d := by
  unfold minDegree at small
  split at small
  next ok =>
    have hr : pop v ≤ min 4 (q-b) := by
      have := pop_le v
      split at small <;> omega
    rw [cut, if_pos ⟨ok.1,ok.2,hr⟩, RetainFrontFloor2752.threshold, RetainFrontFloor2752.budget]
    split at small <;> split <;> omega
  next => omega

theorem row_zero (u q : Nat) (fee : Tariff) (w : State)
    (E L : Nat) (small : q-(w.k+E+L) < minDegree q) (d : Fin 4) (inc fst : Bool) :
    lastRow u q (lane q fee) d inc fst w E L = 0 := by
  apply Low.sum_zero
  intro s _
  apply Low.sum_zero
  intro m _
  simp only [lastMask, lane, if_pos (small_cut small d m (dueWord inc d m)),
    pay, Nat.mul_zero, ite_self]

def term (u q : Nat) (fee : Tariff) (inc fst : Bool) (w : State) (j : Nat) :=
  pay (lastWeight u q w j)
    (tags fun d => lastRow u q (lane q fee) d inc fst w (j%(q+1)) (j/(q+1)))

theorem term_zero (u q : Nat) (fee : Tariff) (inc fst : Bool) (w : State)
    (l e : Nat) (he : e ≤ q) (out : q < w.k + max w.x (minDegree q) + e + l) :
    term u q fee inc fst w ((q+1)*l+e) = 0 := by
  have hm : ((q+1)*l+e)%(q+1) = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hd : ((q+1)*l+e)/(q+1) = l := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  simp only [term, lastWeight, hm, hd]
  split
  next h =>
    have small : q-(w.k+e+l) < minDegree q := by omega
    simp only [tags, row_zero u q fee w e l small, pay, Nat.mul_zero, ite_self, Nat.add_zero]
  next => simp [pay]

def triangular (u q : Nat) (fee : Tariff) (fst : Bool) : Price := fun inc _ w =>
  triangle q (w.k + max w.x (minDegree q)) (term u q fee inc fst w)

theorem triangular_eq (u q : Nat) (fee : Tariff) :
    triangular u q fee = lastPrice u q (lane q fee) := by
  funext fst inc flag w
  exact triangle_eq q _ _ (term_zero u q fee inc fst w)

end RetainPacked2752.FloorLane
