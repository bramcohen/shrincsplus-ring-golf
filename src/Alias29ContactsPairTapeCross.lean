import Alias29ContactsPairTapeColumn
import Alias29ContactsPairTapeRows
namespace Alias29.PairLite.Tape
open Finset Radix
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
variable {S T : Type} [Fintype S] [Fintype T]
theorem cross (R N : ℕ) (x a : S → ℕ) (y b : T → ℕ) (h : ∀ j,b j≤N)
    (p : (∑ i,x i) * (∑ j,y j)<R) :
    unpack R (pack R x a * pack R y (fun j => N-b j)) N = ∑ j,atDegree x a (b j) * y j := by
  let w := fun p : S × T => x p.1 * y p.2
  let g := fun p : S × T => a p.1 + (N-b p.2)
  have z : pack R x a * pack R y (fun j => N-b j)=pack R w g := by
    simp only [pack,w,g,Fintype.sum_prod_type,pow_add,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have y1 : ∑ ij,w ij < R := by simp only [w,Fintype.sum_prod_type,←mul_sum,←sum_mul];exact p
  let L := N + ∑ ij,g ij + 1
  have z1 (ij) : g ij < L := by
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ ij)
    unfold L;omega
  rw [z,recover R w g L z1 y1 N (by unfold L;omega)]
  simp only [atDegree,sum_filter,Fintype.sum_prod_type,w,g,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  have := h j
  split_ifs <;> first | rfl | omega | simp
#print axioms cross
end Alias29.PairLite.Tape
