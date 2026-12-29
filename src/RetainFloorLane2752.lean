import RetainSmallFees2752
import RetainSlotFloor2752

namespace RetainPacked2752.FloorLane
set_option autoImplicit false

def tailSum (M : Nat) (f : Nat → Nat) (n : Nat) :=
  add (fun j => f (M+j)) (n-M)

theorem tail_eq (M : Nat) (f : Nat → Nat) (n : Nat) (h : ∀ j < M, f j = 0) :
    tailSum M f n = add f n := by
  unfold tailSum
  induction n with
  | zero => simp [add]
  | succ n ih =>
    by_cases hn : n < M
    · rw [show n+1-M = n-M by omega, ih, add, h n hn, Nat.add_zero]
    rw [show n+1-M = n-M+1 by omega, add, ih, show M+(n-M) = n by omega, add]

def cut (q r b m : Nat) (d : Fin 4) :=
  if 6 ≤ q ∧ q ≤ 19 ∧ r ≤ min 4 (q-b) then RetainFrontFloor2752.threshold q m d else 0

def Clears (q : Nat) (fee : Tariff) :=
  ∀ d m r b s p y h D, D < cut q r b m d → fee d m r b s p y h D = 0

def body (q : Nat) (fee : Tariff) (d : Fin 4) (w : State) (s m r p t D : Nat) :=
  let b := q-w.k
  let A := w.x
  add (fun k =>
    let h := min q (s+p) + (q-s-b+A-t) - k
    pay (cold q d w (p-t) (D-k))
      (pay (hot q d w false t k) (fee d m r b s p (t-1) h D) +
       pay (hot q d w true t k) (fee d m r b s p t h D))) (D+1)

theorem body_zero {q : Nat} {fee : Tariff} (hc : Clears q fee)
    (d : Fin 4) (w : State) (s m r p t D : Nat) (hd : D < cut q r (q-w.k) m d) :
    body q fee d w s m r p t D = 0 := by
  unfold body
  apply Low.sum_zero
  intro k _
  simp only [hc _ _ _ _ _ _ _ _ D hd, pay, Nat.mul_zero, ite_self, Nat.add_zero]

def lane (q : Nat) (fee : Tariff) : Cells := fun d w s m r =>
  let b := q-w.k
  let A := w.x
  let M := cut q r b m d
  if b < M then 0 else
    add (fun p => add (fun t =>
      if t ≤ A ∧ p+A ≤ b+t then
        tailSum M (body q fee d w s m r p t) (b-p+1)
      else 0) (p+1)) (min 25 b+1)

theorem lane_eq {q : Nat} {fee : Tariff} (hc : Clears q fee) :
    lane q fee = lanePrice q fee := by
  funext d w s m r
  simp only [lane, tail_eq _ _ _ (body_zero hc d w s m r _ _)]
  split
  next h =>
    symm
    apply Low.sum_zero
    intro p _
    apply Low.sum_zero
    intro t _
    split
    · apply Low.sum_zero
      intro D hd
      exact body_zero hc d w s m r p t D (by omega)
    · rfl
  next => rfl

end RetainPacked2752.FloorLane
