import Uniform2754HighSourceOrderedEventOrdMidTail

/-! A local certificate for the root recursion. A date emits a subset of
the remaining pin labels. The inequalities below keep the sum over admissible
canonical splittings at that date, without enumerating complete histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace RunChain
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site}
  {P : Finset Pin} {N : ℕ}

def emission (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) (N t : ℕ) (A : Finset Pin) : ℝ :=
  ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (SplitsR (roots t) A),
    ((∏ x ∈ roots t, kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g : ℚ) : ℝ)

structure SplitBound (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) (N : ℕ) (V : ℕ → Finset Pin → ℝ) : Prop where
  terminal : ∀ B ⊆ P, (if B = ∅ then (1:ℝ) else 0) ≤ V N B
  step : ∀ t < N, ∀ B ⊆ P,
    ∑ A ∈ B.powerset, emission q r F roots a b P N t A * V (t+1) (B \ A) ≤ V t B

theorem SplitBound.le {V : ℕ → Finset Pin → ℝ} (hv : SplitBound q r F roots a b P N V)
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (n t : ℕ) (h : t+n = N) (B : Finset Pin) (hB : B ⊆ P) :
    ((Rcrec2 q r F roots a b P N n t B : ℚ):ℝ) ≤ V t B := by
  induction n generalizing t B with
  | zero =>
    rw [Nat.add_zero] at h
    subst t
    simpa only [Rcrec2, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one] using hv.terminal B hB
  | succ n ih =>
    rw [Rcrec2, Rat.cast_sum]
    refine le_trans ?_ (hv.step t (by omega) B hB)
    refine sum_le_sum fun A _ => ?_
    rw [Rat.cast_sum, emission, sum_mul]
    refine sum_le_sum fun g _ => ?_
    rw [Rat.cast_mul]
    refine mul_le_mul_of_nonneg_left (ih (t+1) (by omega) _ (sdiff_subset.trans hB)) ?_
    exact_mod_cast prod_nonneg (s := roots t) (fun x _ =>
      kidFac2_nonneg hr (roots t) P (Sfix2_nonneg hr roots ha hb P N) t x g)

/-- A sufficient condition using independent prices for labels emitted at
this date, and a budget for each label still to be emitted. -/
theorem split_of_prices (G : ℕ → ℝ) (v w : ℕ → Pin → ℝ)
    (hg : ∀ t, 0 ≤ G t) (hv : ∀ t p, 0 ≤ v t p) (hw : ∀ t p, 0 ≤ w t p)
    (hterm : 1 ≤ G N)
    (hlocal : ∀ t < N, ∀ A ⊆ P, emission q r F roots a b P N t A * G (t+1) ≤
      G t * ∏ p ∈ A, w t p)
    (hcarry : ∀ t < N, ∀ p ∈ P, w t p + v (t+1) p ≤ v t p) :
    SplitBound q r F roots a b P N (fun t B => G t * ∏ p ∈ B, v t p) := by
  constructor
  · intro B _
    split
    · subst B; simpa using hterm
    · exact mul_nonneg (hg N) (prod_nonneg fun p _ => hv _ p)
  · intro t ht B hB
    have he : ∏ p ∈ B, (w t p + v (t+1) p) ≤ ∏ p ∈ B, v t p :=
      prod_le_prod (fun p _ => add_nonneg (hw _ _) (hv _ _)) (fun p hp => hcarry t ht p (hB hp))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (hg t))
    rw [prod_add, mul_sum]
    refine sum_le_sum fun A hA => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlocal t ht A ((mem_powerset.mp hA).trans hB))
      (prod_nonneg fun p _ => hv _ p)

#print axioms SplitBound.le
#print axioms split_of_prices
end
end RunChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
