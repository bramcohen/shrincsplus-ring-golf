import Alias29BlockMatrix
import Alias29PlainTail
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
theorem factorCeil (p x y f g r : ℕ) (hy : y>0) (h : f+g ≤ r) :
    ((p:ℚ) / y * 2^f) * (2^g * dyad x) ≤ 2^r * dyad (Integer.ceil (p*x) y) := by
  calc
    _ = (2:ℚ)^(f+g)*(dyad (p*x) / y) := by rw [pow_add,dyadMul];ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) h) (dyadCeil _ _ hy)
      (by unfold dyad;positivity) (by positivity)
def broadEntry (u q b k a c : ℕ) :=
  let s := starts u b
  if Integer.blocked s a c then 0 else
    Integer.ceil (Integer.coef (Integer.pair 1^(q-k)) a c *
      Integer.plainTail (Integer.shape b) s k a c (Integer.memo (Integer.uniform u q (10-b))))
      (2048^(a+c))
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem broadBound (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (r a c : ℕ) (ha : a<29) (hc : c<29)
    (hn : ∀ i, tag (o.count.k+a+c) i=false) :
    normalizedEntry u b (Fintype.card H) o.count tag (price u (Fintype.card H) (b+1)) r a c ≤
    2^reservePower o.count * dyad (broadEntry u (Fintype.card H) b o.count.k a c) := by
  by_cases h : o.count.k+a+c ≤ Fintype.card H ∧ Integer.blocked (starts u b) a c=false
  · rw [entryFact _ _ _ _ _ _ _ _ _ h.1 h.2]
    have p := plainPrice u b (starts u b) (Fintype.card H) r o.count.k a c o.count tag
      (legalStarts hu b) h.2 (h.1.trans hq) h.1 hn
    refine (mul_le_mul_of_nonneg_left p (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (coefUpper o hu hb hq a c ha hc)
      (by unfold dyad;positivity)).trans ?_
    simp only [broadEntry,h.2,Bool.false_eq_true,if_false]
    have e := factorCeil (Integer.coef (Integer.pair 1^(Fintype.card H-o.count.k)) a c)
      (Integer.plainTail (Integer.shape b) (starts u b) o.count.k a c
        (Integer.memo (Integer.uniform u (Fintype.card H) (10-b))))
      (2048^(a+c)) (o.count.ty+o.count.tz) (forwardPower o.count (Fintype.card H) (o.count.k+a+c))
      (reservePower o.count) (by positivity) (by unfold forwardPower reservePower;omega)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using e
  simp only [Integer.blocked,decide_eq_false_iff_not] at h
  simp only [normalizedEntry,h,if_false]
  unfold dyad;positivity
#print axioms broadBound
end
end Short2755.Primary.RootGame.Alias29.Reentry
