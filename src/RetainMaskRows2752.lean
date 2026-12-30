import RetainRankDispatch2752
import RetainDiagonalPrice2752
import RetainLaneInterval2752

namespace RetainPacked2752.MaskRows
open FloorLane
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem commute (f : Nat → Nat → Nat) (n m : Nat) :
    add (fun s => add (f s) m) n = add (fun i => add (fun s => f s i) n) m := by
  induction n with
  | zero =>
    symm
    apply Low.sum_zero
    intros
    rfl
  | succ n ih =>
    rw [add, ih, ← sumPair]
    rfl

def stripe (u q : Nat) (C : Cells) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L m : Nat) :=
  let b := q-(w.k+E+L)
  let l := dueWord inc d m
  let r := pop l
  if m.testBit d.val ∧ (fst = false ∨ 0 < r) ∧
      r*2 ≤ E+L ∧ E+L < 26+r*2 ∧ b+r ≤ q ∧ cut q r b m d ≤ b then
    add (fun s => pay ((if 0 < r then 1 else 4) *
      (RankDispatch.digit u w.k E L l m true s + RankDispatch.digit u w.k E L l m false s))
      (C d {w with k := w.k+E+L} s m r)) (q-b-r+1)
  else 0

private theorem same (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    add f n = add g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, add, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem stripe_eq (law : RetainRankAxes2752.Law 7) (u q : Nat) (fee : Tariff) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L m : Nat) :
    stripe u q (lane q fee) d inc fst w E L m =
      add (fun s => lastMask u q (lane q fee) d inc fst w E L s m) (w.k+E+L+1) := by
  let r := pop (dueWord inc d m)
  let b := q-(w.k+E+L)
  let f := fun s => lastMask u q (lane q fee) d inc fst w E L s m
  simp only [stripe, RankDispatch.digit_eq law]
  split
  next ok =>
    obtain ⟨bit,first,lo,hi,hr,_⟩ := ok
    have tail (s : Nat) (hs : q-b-r+1 ≤ s) (_ : s < w.k+E+L+1) : f s = 0 := by
      have h : ¬ (s+b+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2) := by omega
      unfold b r at h
      simp only [f, lastMask, if_pos bit, if_pos first, maskWeight, if_neg h, pay, if_true]
    refine Eq.trans ?_ (truncate f _ _ (by unfold b; omega) tail).symm
    apply same
    intro s hs
    have h : s+b+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2 := ⟨by omega,lo,hi⟩
    unfold b r at h
    simp only [f, lastMask, if_pos bit, if_pos first, maskWeight, if_pos h]
  next bad =>
    symm
    apply Low.sum_zero
    intro s _
    by_cases h : m.testBit d.val ∧ (fst = false ∨ 0 < r) ∧
        s+b+r ≤ q ∧ r*2 ≤ E+L ∧ E+L < 26+r*2
    · have hc : b < cut q r b m d := Nat.lt_of_not_le fun hc =>
        bad ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2,by omega,hc⟩
      simp [lastMask, lane, show q-(w.k+E+L) < cut q (pop (dueWord inc d m))
        (q-(w.k+E+L)) m d from hc, pay]
    · simp only [lastMask, maskWeight]
      split
      · split
        · split
          · exact False.elim (h ⟨by assumption,by assumption,by assumption⟩)
          · rfl
        · rfl
      · rfl

def rows (u q : Nat) (fee : Tariff) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L : Nat) :=
  add (stripe u q (LaneSupport.clipped q fee) d inc fst w E L) 16

theorem rows_eq (law : RetainRankAxes2752.Law 7) (u q : Nat) (hq : q ≤ 28) (fee : Tariff) (d : Fin 4) (inc fst : Bool)
    (w : State) (E L : Nat) :
    rows u q fee d inc fst w E L = lastRow u q (lane q fee) d inc fst w E L := by
  rw [rows, LaneSupport.clipped_eq q hq, lastRow, commute]
  apply same
  intro m _
  exact stripe_eq law u q fee d inc fst w E L m

def price (u q : Nat) (fee : Tariff) (fst : Bool) : Price := fun inc _ w =>
  let K := w.k + max w.x (minDegree q)
  if K ≤ q then
    add (fun r => FloorLane.factor q w.k r * add (fun l =>
      pay (incoming u 7 q w ((q+1)*l+(r-l)))
        (tags fun d => rows u q fee d inc fst w (r-l) l)) (r+1)) (q-K+1)
  else 0

theorem price_eq (law : RetainRankAxes2752.Law 7) (u q : Nat) (hq : q ≤ 28) (fee : Tariff) :
    price u q fee = triangular u q fee := by
  rw [← diagonal_eq]
  funext fst inc flag w
  simp only [price, rows_eq law u q hq, diagonal]
  rfl

end RetainPacked2752.MaskRows
