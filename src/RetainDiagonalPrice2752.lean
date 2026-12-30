import RetainDiagonal2752

namespace RetainPacked2752.FloorLane
set_option autoImplicit false

private theorem eqOn (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    add f n = add g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, add, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem distribute (n a : Nat) (f : Nat → Nat) :
    a * add f n = add (fun i => a * f i) n := by
  induction n with
  | zero => exact Nat.mul_zero _
  | succ n ih => rw [add, Nat.mul_add, ih]; rfl

private theorem paid (a b : Nat) : pay a b = a*b := by
  unfold pay
  split
  next h => rw [h, Nat.zero_mul]
  next => rfl

def piece (u q : Nat) (fee : Tariff) (inc fst : Bool) (w : State) (r l : Nat) :=
  pay (incoming u 7 q w ((q+1)*l+(r-l)))
    (tags fun d => lastRow u q (lane q fee) d inc fst w (r-l) l)

def factor (q k r : Nat) := 4096^(q-r) * 23120^(q-(k+r))

theorem piece_eq (u q : Nat) (fee : Tariff) (inc fst : Bool) (w : State)
    (r l : Nat) (hr : w.k + w.x + r ≤ q) (hl : l ≤ r) :
    factor q w.k r * piece u q fee inc fst w r l =
      term u q fee inc fst w ((q+1)*l+(r-l)) := by
  have hm : ((q+1)*l+(r-l))%(q+1) = r-l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hd : ((q+1)*l+(r-l))/(q+1) = l := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  simp only [piece, term, lastWeight, paid, hm, hd, Nat.add_assoc,
    Nat.sub_add_cancel hl, if_pos (show w.k + (w.x + r) ≤ q by omega), factor]
  ac_rfl

def diagonal (u q : Nat) (fee : Tariff) (fst : Bool) : Price := fun inc _ w =>
  let K := w.k + max w.x (minDegree q)
  if K ≤ q then
    add (fun r => factor q w.k r * add (piece u q fee inc fst w r) (r+1)) (q-K+1)
  else 0

theorem diagonal_eq (u q : Nat) (fee : Tariff) :
    diagonal u q fee = triangular u q fee := by
  funext fst inc flag w
  simp only [diagonal, triangular, triangle]
  split
  next ok =>
    let K := w.k + max w.x (minDegree q)
    let F := fun l e => term u q fee inc fst w ((q+1)*l+e)
    refine Eq.trans ?_ (Eq.trans (reindexRows F (q-K+1)).symm ?_)
    · apply eqOn
      intro r hr
      rw [distribute]
      apply eqOn
      intro l hl
      unfold K at hr
      exact piece_eq u q fee inc fst w r l (by omega) (by omega)
    · apply eqOn
      intro l hl
      rw [show q-K+1-l = q-K-l+1 by omega]
  next => rfl

end RetainPacked2752.FloorLane
