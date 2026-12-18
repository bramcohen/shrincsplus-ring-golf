import Uniform2754ChainRepairGapClipSkip
import Uniform2754ChainRepairGapClipIdle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure Estimate (n u cut : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (D : ℕ → ℚ) : Prop where
  pos : ∀ a,0 ≤ D a
  out : ∀ s r,0 ≤ V s r ∧ V s r ≤ D b.val
  cap : ∀ a,a < b.val → ∀ i j w,0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ D a
  last : ∀ i j w s,FitsSummary n w s →
    packed u b.val n s (clipped n (w.k+w.x) cut
      (shortCell u n b c (s.pop 0) i (V s)) (D b.val)) ≤ Q b.val i j w ∨ swell n * D b.val ≤ Q b.val i j w
  next : ∀ a,a < b.val → ∀ i j w s,FitsSummary n w s →
    packed u a n s (clipped n (w.k+w.x) cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (D a)) ≤ Q a i j w ∨ swell n * D a ≤ Q a i j w

theorem Estimate.toWord {b : Fin 11} {c cut : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    {D : ℕ → ℚ} (h : Estimate n u cut b c V Q D) (hu : Width u) (hi : n≤73) (hc : c<4) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    unfold compressed
    have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
        avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
      unfold avg
      rw [sum_comm,sum_div]
      exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
    rw [linear]
    refine paidRow hu b.isLt t _ ?_ (h.pos b.val) ?_ (h.last i j w _ (FitsSummary.ofDesc t))
    · intro p;rw [shortCell,countsLoad];rfl
    intro p m
    let M := V (summary b.val g)
    let k := (atAge b.val g 0).card
    change shortCell u n b c k i M (load p false) (load p true) ≤ _
    have pos : ∀ r,0 ≤ M r := fun _ => (h.out _ _).1
    by_cases e : load p false + load p true = 0
    · rw [e,pow_zero,one_mul]
      exact (zeroShort b hc i M m t.reach.1 pos e).trans (h.out _ _).2
    have z := capLoads t m
    exact (extraShort b hc i M m t.reach.1 pos (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (h.out _ _).2 (by positivity))
  intro a ha i j g w t
  refine paidRow hu (ha.trans b.isLt) t _ ?_ (h.pos a) ?_ (h.next a ha i j w _ (FitsSummary.ofDesc t))
  · intro p;rw [countsLoad]
  intro p m
  have nn := fun i j w => (h.cap a ha i j w).1
  have le := fun i j w => (h.cap a ha i j w).2
  by_cases e : load p false + load p true = 0
  · rw [e,pow_zero,one_mul]
    exact zeroLong m t i j nn le e
  have z := capLoads t m
  exact extraLong m t i j nn le (by omega) (by omega)
#print axioms Estimate.toWord
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
