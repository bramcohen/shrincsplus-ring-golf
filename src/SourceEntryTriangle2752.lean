import SourceTwoCold2752

/-! SourceLean2752.md, Select hot rows before the two cold sums. -/
namespace RetainPacked2752.LaneFold
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem square_sum (q : Nat) (f : Nat → Nat) :
    add f ((q+1)^2) =
      ∑ L ∈ range (q+1), ∑ E ∈ range (q+1), f (E+(q+1)*L) := by
  have rect (n : Nat) : (∑ j ∈ range ((q+1)*n), f j) =
      ∑ L ∈ range n, ∑ E ∈ range (q+1), f (E+(q+1)*L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      conv_rhs => rw [sum_range_succ]
      rw [Nat.mul_succ, sum_range_add, ih]
      exact congrArg₂ Nat.add rfl (Finset.sum_congr rfl fun i _ =>
        congrArg f (Nat.add_comm _ _))
  rw [asSum, pow_two, rect]

def entryScan (q : Nat) (w : State) (F : Plane) :=
  if w.k+w.x ≤ q then
    let V := Pool.shifted 16 7 q w
    let n := q-w.k-w.x
    add (fun L => add (fun E => pay (V (E+(q+1)*L))
      (4096^(q-(E+L))*23120^(q-(w.k+E+L))*F E L)) (n-L+1)) (n+1)
  else 0

theorem entryScan_eq (q : Nat) (w : State) (F : Plane) :
    entryScan q w F =
      add (fun j => pay (lastWeight 16 q w j) (F (j%(q+1)) (j/(q+1)))) ((q+1)^2) := by
  let g := fun L E => pay (incoming 16 7 q w (E+(q+1)*L))
    (4096^(q-(E+L))*23120^(q-(w.k+E+L))*F E L)
  rw [square_sum]
  trans ∑ L ∈ range (q+1), ∑ E ∈ range (q+1),
    if w.k+w.x+E+L ≤ q then g L E else 0
  · unfold entryScan
    split
    next h =>
      simp only [asSum, Pool.shifted_eq]
      trans ∑ L ∈ range (q-w.k-w.x+1), ∑ E ∈ range (q+1),
        if w.k+w.x+E+L ≤ q then g L E else 0
      · refine Finset.sum_congr rfl fun L hL => ?_
        simp only [mem_range] at hL
        calc
          _ = ∑ E ∈ range (q-w.k-w.x-L+1),
              if w.k+w.x+E+L ≤ q then g L E else 0 := by
            refine Finset.sum_congr rfl fun E hE => ?_
            simp only [mem_range] at hE
            rw [if_pos (by omega)] <;> rfl
          _ = _ := by
            refine Finset.sum_subset (range_mono (by omega)) fun E _ hE => ?_
            simp only [mem_range] at hE
            exact if_neg (by omega)
      · refine Finset.sum_subset (range_mono (by omega)) fun L _ hL => ?_
        simp only [mem_range] at hL
        exact Finset.sum_eq_zero fun E _ => if_neg (by omega)
    next h =>
      symm
      exact Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun E _ => if_neg (by omega)
  · refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun E hE => ?_
    simp only [mem_range] at hE
    simp only [lastWeight, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hE,
      Nat.add_mul_div_left _ _ (Nat.succ_pos q), Nat.div_eq_of_lt hE, zero_add,
      pay_mul, g]
    split <;> simp [mul_assoc]

#print axioms square_sum
#print axioms entryScan_eq
end RetainPacked2752.LaneFold
