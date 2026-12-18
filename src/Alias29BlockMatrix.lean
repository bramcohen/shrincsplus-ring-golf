import Alias29SelectionSupport
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
theorem toGrid (n : ℕ) (p : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (29*n), p (i%29) (i/29) = ∑ c ∈ range n, ∑ a ∈ range 29, p a c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ n]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show (29*n+i)%29=i by omega,show (29*n+i)/29=n by omega]
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem matrixEq (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (F : Next) (r : ℕ) :
    blockSum u b (Fintype.card H) o.count tag F r =
    ∑ c ∈ range 29, ∑ a ∈ range 29,
      normalizedEntry u b (Fintype.card H) o.count tag F r a c := by
  rw [blockSum,←toGrid]
  exact sum_congr rfl fun i hi => normalizedAt o hu hb hq tag F r i (mem_range.mp hi)
theorem entryFact (u b q r a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (ht : z.k+a+c ≤ q) (hb : Integer.blocked (starts u b) a c=false) :
    normalizedEntry u b q z tag F r a c =
    ((Integer.coef (rawPoly u b q z) a c:ℚ) / (den u b:ℚ)^(a+c)) *
      (blockFee b (starts u b) q r z.k a c z tag F / (16*(radix b:ℚ))^(z.k+a+c)) := by
  simp only [Integer.blocked,decide_eq_false_iff_not] at hb
  simp only [normalizedEntry,ht,hb,not_false_eq_true,and_self,if_true]
  ring
#print axioms matrixEq
end
end Short2755.Primary.RootGame.Alias29.Reentry
