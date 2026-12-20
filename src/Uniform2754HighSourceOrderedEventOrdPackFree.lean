import Uniform2754HighSourceOrderedEventOrdPackBinomial
import Uniform2754HighSourceOrderedEventOrdWinCoefficients

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

theorem free_read (B m n x y u v d D : ℕ) (h : (x+y)^m * (u+v)^n < B)
    (hd : d ≤ m+n) :
    convEntry (binWeight (x / (D:ℚ)) (y / (D:ℚ)) m)
      (binWeight (u / (D:ℚ)) (v / (D:ℚ)) n) d =
    (pairRead B m n x y u v d : ℚ) / D^(m+n) := by
  rw [pair_read h hd,paired_sum,←conv_sum m d _ _ (by
    intro i hi
    simp [binWeight,Nat.choose_eq_zero_of_lt hi])]
  unfold countPay
  rw [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  dsimp only
  split
  · rw [normalized,normalized,div_mul_div_comm,pow_add,Nat.cast_mul]
  simp

structure PairData where
  base : ℕ
  m : ℕ
  n : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  D : ℕ
  cap : (x+y)^m * (u+v)^n < base

variable (P : PairData) (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (w : Days → ℚ)

structure Fits : Prop where
  first : winFactor k a p S w true 0 = P.x / (P.D:ℚ)
  first_inc : winFactor k a p S w true 1 - winFactor k a p S w true 0 = P.y / (P.D:ℚ)
  second : winFactor k a p S w false 0 = P.u / (P.D:ℚ)
  second_inc : winFactor k a p S w false 1 - winFactor k a p S w false 0 = P.v / (P.D:ℚ)

theorem free_eq (hf : Fits P k a p S w) (d : ℕ) (hd : d ≤ P.m+P.n) :
    convEntry (winWeight k a p S w true P.m) (winWeight k a p S w false P.n) d =
    (pairRead P.base P.m P.n P.x P.y P.u P.v d : ℚ) / P.D^(P.m+P.n) := by
  simp only [winWeight,hf.first_inc,hf.second_inc]
  rw [hf.first,hf.second]
  exact free_read _ _ _ _ _ _ _ _ _ P.cap hd

#print axioms free_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
