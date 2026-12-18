import Alias29OverflowRead
import Alias29GridOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000
set_option exponentiation.threshold 4000
theorem sameShape (b : ℕ) : Integer.shape b = canonBlock b := rfl
theorem asField (x i : ℕ) :
    Integer.field x i = unpack Paths.base x i := by
  rw [Integer.field,Radix.field,Nat.shiftRight_eq_div_pow,Paths.base,pow_mul];rfl
theorem markRead (b s d k a c i : ℕ) (hs : s ≤ 4) (hd : d ∈ Set.Icc 1 4) :
    Integer.field (Integer.marked (Integer.shape b) s d k a c) i =
    unpack Paths.base (FastRows.markValue b s d k a c FastRows.base).toNat i := by
  rw [asField,←markCorrect _ _ _ _ _ _ hs hd];rfl
def flatTerm (b s q k a c : ℕ) (z : Count) (F : Next) (i : ℕ) :=
  (Integer.scalar (Integer.shape b) s k a c i:ℚ) * F (z.next q (k+a+c) i 0) 0
def divCost (b k a c : ℕ) := (Integer.divisor (Integer.shape b) k a c:ℚ)
theorem flatBill (b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (hs : s ≤ 4) (ht : k+a+c ≤ 28) (hl : k+a+c≥7 ∨ k=0) :
    blockFee b s q r k a c z tag F / (16*(radix b:ℚ))^(k+a+c) =
    (∑ i ∈ range (k+a+c+1), flatTerm b s q k a c z F i) / divCost b k a c := by
  have hr : (0:ℚ) < radix b := by exact_mod_cast (limits b).1
  unfold blockFee
  dsimp only
  by_cases h : k+a+c≥7
  · rw [if_pos h,Frame.columnSum,sum_div,sum_div]
    apply sum_congr rfl
    intro i hi
    rw [overflowRead _ _ _ _ _ hs ht i (by have := mem_range.mp hi;omega)]
    simp only [flatTerm,Integer.scalar,divCost,Integer.divisor,h,if_true,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    field_simp
  have hk := hl.resolve_left h
  subst k
  rw [if_neg h,if_pos rfl,Frame.columnSum,sum_div,sum_div]
  apply sum_congr rfl
  intro i hi
  have hv : Integer.scalar (Integer.shape b) s 0 a c i =
      unpack Paths.base (FastRows.markValue b s 4 0 a c FastRows.base).toNat i := by
    rw [Integer.scalar,if_neg h,if_pos rfl]
    split
    · rename_i hh
      rw [←markCorrect _ _ _ _ _ _ hs (by constructor <;> decide),
        clearZero _ _ _ _ hs (by tauto),Int.toNat_zero,Radix.field]
      simp
    exact markRead b s 4 0 a c i hs (by constructor <;> decide)
  rw [flatTerm,hv,divCost,Integer.divisor,if_neg h,if_pos rfl,sameShape,show FastRows.radix (canonBlock b) = radix b from (canonData b).1]
  push_cast
  field_simp
#print axioms flatBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
