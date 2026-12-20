import Uniform2754HighSourceOrderedEventOrdGuardFraction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def numerator (w : GuardWord) (q c : ℕ) : ℤ :=
  ∑ J : Atoms, (-1 : ℤ) ^ J.card *
    ((avoids (compDigits w) J : ℤ) ^ c * (bgCount w J : ℤ) ^ (q-c))

def divisor (q c : ℕ) : ℕ := 1020^c * (510 * 2048)^(q-c)

theorem integer_word (w : GuardWord) (q c : ℕ) :
    wordPrice w q c = (numerator w q c : ℚ) / divisor q c := by
  unfold wordPrice guardVal numerator divisor
  have hd : (Fintype.card LastDraw : ℚ) = 1020 := by norm_num [LastDraw,Fintype.card_prod]
  rw [Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro J _
  rw [avoid_fraction,hd,bg_fraction]
  push_cast
  rw [div_pow,div_pow,div_mul_div_comm,←mul_div_assoc]
  norm_num

def total (q c : ℕ) : ℤ := ∑ r : Fin 255, numerator (lastOf r) q c

theorem integer_last (q c : ℕ) :
    lastPrice q c = (total q c : ℚ) / (255 * divisor q c) := by
  unfold lastPrice avg total
  simp only [integer_word,←sum_div,Int.cast_sum,Fintype.card_fin,Nat.cast_ofNat]
  rw [div_div, mul_comm (255 : ℚ)]

#print axioms integer_last
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
