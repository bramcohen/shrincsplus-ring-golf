import Alias29ContactsPairKernelVector
import Alias29ContactsPairKernelDotEq
namespace Alias29.PairLite
open Finset
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000

theorem flatAt (j s : ℕ) (G : Gain) (h : j<6) : flat G (s*6+j) =
    G (decide (j%2=1)) (j/2) s := by
  rw [flat,show (s*6+j)%2=j%2 by omega,
      show (s*6+j)%6=j by omega,show (s*6+j)/6=s by omega]
theorem flatten (n : ℕ) (G H : Gain) :
    (∑ j ∈ range (n*6), flat G j * flat H j) =
      ∑ s ∈ range n, ∑ a : Fin 3, ∑ o : Bool, G o a.val s * H o a.val s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n]
    apply congrArg (_ + ·)
    have y : (∑ j ∈ range 6, flat G (n*6+j)*flat H (n*6+j)) =
        ∑ j ∈ range 6, G (decide (j%2=1)) (j/2) n * H (decide (j%2=1)) (j/2) n := by
      apply sum_congr rfl
      intro j hj
      simp only [flatAt j n _ (mem_range.mp hj)]
    rw [y]
    norm_num [sum_range_succ,Fin.sum_univ_succ,Fintype.sum_bool]
    ring

theorem contractedEq (A : Cells) (u b k d : ℕ) (wide i : Bool) (G : Gain) (e : ℕ)
    (h : e<groups wide d) :
    contracted A u b k d wide i G e =
      ∑ s ∈ range (k+d+1), ∑ a : Fin 3, ∑ o : Bool,
        kernel A u b k d e wide i o a.val s * G o a.val s := by
  rw [contracted,dotEq _ _ _ _ _ _ h]
  exact flatten _ _ _
#print axioms contractedEq
end Alias29.PairLite
