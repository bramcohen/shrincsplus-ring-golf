import Uniform2752LargeFirstDigits
import Uniform2752LargeFirstRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Rank

def targets (words : List Letter) (L : Law) (f : Option (Fin 4)) (i : FirstState)
    (m : Fin 15) := words.map (blocks words L.support f i.1.val (m.val-must f))

def bill (words : List Letter) (L : Law) (f : Option (Fin 4)) (i h : FirstState)
    (m : Fin 15) (p : Miss → ℚ) :=
  if L.feasible f i h m then
    let ys := population (targets words L f i m)
    (((L.price i.2 - i.1.val).descFactorial (m.val-must f) : ℕ) : ℚ) *
      ((∑ x, (massAt ys h.1.val x : ℚ) * p (ys.get x).miss) /
        denominator L.words i.1.val m.val f)
  else 0

def realized (words : List Letter) (L : Law) : Prop :=
  ∃ hn, L = makeLaw words hn L.support L.price

theorem bill_le {words : List Letter} {L : Law} (valid : realized words L)
    (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15)
    (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    bill words L f i h m p ≤ ∑ D, L.pay f i h m D * p D := by
  unfold bill
  split
  · next ok =>
    apply row_payment _ _ _ _ _ _ ok _ p hp
    obtain ⟨hn,eq⟩ := valid
    rw [eq]
    rfl
  · next bad => simp [Law.pay,bad]

end Rank

namespace Slots

def toll (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState)
    (a : Option (Fin 4)) (D : Miss) :=
  if pass j z D i h then s.weight (a.elim D D.erase) else 0

theorem toll0 (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState)
    (a : Option (Fin 4)) (D : Miss) : 0 ≤ s.toll j z i h a D := by
  unfold toll
  split
  · exact s.weight0 _
  · exact le_rfl

variable {s : Slots} {words : List Rank.Letter} (valid : Rank.realized words s.law)
include valid

theorem ordinary_le (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    Rank.bill words s.law none i h m (s.toll j z i h none) ≤
      (s.ordinary j z).pay i h m := by
  simpa only [toll,Option.elim,ordinary,mul_ite,mul_zero] using
    Rank.bill_le valid none i h m _ (s.toll0 j z i h none)

theorem modified_le (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    (∑ a, (s.free a * Rank.bill words s.law none i h m (s.toll j z i h (some a)) +
      s.force a * Rank.bill words s.law (some a) i h m (s.toll j z i h none))) ≤
      (s.modified j z).pay i h m := by
  rw [decompose]
  refine sum_le_sum fun a _ => add_le_add (mul_le_mul_of_nonneg_left ?_ (s.free0 a))
    (mul_le_mul_of_nonneg_left ?_ (s.force0 a))
  · simpa only [toll,Option.elim,single,Bool.false_eq_true,if_false,mul_ite,mul_zero] using
      Rank.bill_le valid none i h m _ (s.toll0 j z i h (some a))
  · simpa only [toll,Option.elim,single,if_true,mul_ite,mul_zero] using
      Rank.bill_le valid (some a) i h m _ (s.toll0 j z i h none)

end Slots

#print axioms Rank.bill_le
#print axioms Slots.ordinary_le
#print axioms Slots.modified_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
