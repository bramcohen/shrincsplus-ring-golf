import RetainLaneZeros2752
import RetainFinalTriangle2752

namespace RetainPacked2752.LaneSupport
open FloorLane
set_option autoImplicit false
set_option maxHeartbeats 800000

def item (q : Nat) (fee : Tariff) (d : Fin 4) (w : State) (s m r p t D k : Nat) :=
  let b := q-w.k
  let h := min q (s+p) + (q-s-b+w.x-t) - k
  pay (cold q d w (p-t) (D-k))
    (pay (hot q d w false t k) (fee d m r b s p (t-1) h D) +
     pay (hot q d w true t k) (fee d m r b s p t h D))

def interval (q : Nat) (fee : Tariff) (d : Fin 4) (w : State) (s m r p t D : Nat) :=
  tailSum (D+p-t-(q-w.k-w.x)) (item q fee d w s m r p t D) (min D (w.x-t)+1)

theorem interval_eq (q : Nat) (hq : q ≤ 28) (fee : Tariff) (d : Fin 4) (w : State)
    (s m r p t D : Nat) (ht : t ≤ p) (hp : p+D ≤ q-w.k) :
    interval q fee d w s m r p t D = body q fee d w s m r p t D := by
  let f := item q fee d w s m r p t D
  have low : ∀ k < D+p-t-(q-w.k-w.x), f k = 0 := by
    intro k hk
    have hz := coldZero q d w (x := p-t) (y := D-k) (by omega) (by omega)
    simp [f, item, hz, pay]
  have high : ∀ k, min D (w.x-t)+1 ≤ k → k < D+1 → f k = 0 := by
    intro k hk hk'
    have hz (v : Bool) := hotZero q d w v (x := t) (y := k) (by omega) (by omega)
    simp [f, item, hz, pay]
  rw [interval, tail_eq _ _ _ low]
  exact (truncate f _ (D+1) (by omega) high).symm

private theorem sumOn (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    add f n = add g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, add, ih (fun i hi => h i (by omega)), h n (by omega)]

def clipped (q : Nat) (fee : Tariff) : Cells := fun d w s m r =>
  let b := q-w.k
  let M := cut q r b m d
  if b < M then 0 else
    add (fun p => add (fun t =>
      if t ≤ w.x ∧ p+w.x ≤ b+t then
        tailSum M (interval q fee d w s m r p t) (b-p+1)
      else 0) (p+1)) (min 25 b+1)

theorem clipped_eq (q : Nat) (hq : q ≤ 28) (fee : Tariff) :
    clipped q fee = lane q fee := by
  funext d w s m r
  simp only [clipped, lane]
  split
  · rfl
  apply sumOn
  intro p hp
  apply sumOn
  intro t ht
  split
  · unfold tailSum
    apply sumOn
    intro j hj
    apply interval_eq q hq <;> omega
  · rfl

end RetainPacked2752.LaneSupport
