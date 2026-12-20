import Uniform2754HighSourceOrderedEventOrdPackRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

structure Input where
  base : ℕ
  x : ℕ → ℕ
  plus : ℕ → ℕ
  minus : ℕ → ℕ
  tail : ℕ → ℕ
  dx : ℕ
  dy : ℕ
  dz : ℕ

namespace Input
variable (P : Input) (m n : ℕ)

def cap (g : ℕ → ℕ) := product m n P.x g (reverseTail m n P.tail) 1 < P.base

def price : ℚ :=
  ((extract m n P.x P.plus P.tail P.base : ℚ) - extract m n P.x P.minus P.tail P.base) /
    (P.dx * P.dy * P.dz : ℚ)

def a (i : ℕ) : ℚ := (P.x i : ℚ) / P.dx
def b (j : ℕ) : ℚ := ((P.plus j : ℚ) - P.minus j) / P.dy
def c (k : ℕ) : ℚ := (P.tail k : ℚ) / P.dz

theorem price_eq (hp : P.cap m n P.plus) (hn : P.cap m n P.minus) :
    P.price m n = ∑ i ∈ range (m+1), P.a i *
      ∑ j ∈ range (n+1), P.b j * P.c (min n (i+j)) := by
  rw [price,read_product _ _ _ _ _ hp,read_product _ _ _ _ _ hn]
  simp only [Nat.cast_sum,←sum_sub_distrib,sum_div,mul_sum,Nat.cast_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold a b c
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms price_eq
end Input
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
