import HeavyWordDigits2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Polynomial
variable {R L : Type} [Fintype R] [Fintype L]
  (below : R → R → Fin 4 → Bool) (S : L → Finset (Fin 5))

def exactWords (h : ℕ) (M : Mask) :=
  (recover (inclusive below S h) M).toNat

def physicalWords (b : Word) (h : ℕ) (M : Mask) :=
  ∑ z : R, ((feasible (R:=R) S b h).filter fun x => common below z b x = M).card

theorem signed_eq (b : Word) (h : ℕ) (M : Mask) :
    recover (inclusive below S h) M = (physicalWords below S b h M : ℤ) := by
  unfold physicalWords
  rw [Nat.cast_sum]
  simp_rw [fun z => (mask_count below S z b M h).symm]
  simp only [recover,inclusive_eq,Nat.cast_sum,mul_sum]
  rw [sum_comm]

theorem signed_nn (h : ℕ) (M : Mask) : 0 ≤ recover (inclusive below S h) M := by
  rw [signed_eq below S (fun _ => false)]
  exact Int.natCast_nonneg _

theorem exact_eq (b : Word) (h : ℕ) (M : Mask) :
    exactWords below S h M = physicalWords below S b h M := by
  rw [exactWords,signed_eq below S b,Int.toNat_natCast]

#print axioms signed_eq
#print axioms signed_nn
#print axioms exact_eq
end Words
end
end Uniform2752.Heavy.Middle
