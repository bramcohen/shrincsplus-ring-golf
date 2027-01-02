import Uniform2754HighSourceConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges
noncomputable section
open Finset Contacts Batch
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace Tilt
variable {X I J : Type} [Fintype X]

theorem subsetSum (S : Finset I) :
    (∑ U ∈ S.powerset, (4:ℚ)^U.card) = 5^S.card := by
  simpa [show (1:ℚ)+4=5 by norm_num] using
    (Finset.prod_one_add (f:=fun _ : I => (4:ℚ)) S).symm

theorem meanOver (S : Finset I) (f : X → I → ℚ) :
    avg (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, avg (fun x => f x i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem splitMoment (A : X → Prop) (S : Finset I) (T : Finset J)
    (old : X → Finset I) (fresh : X → Finset J) (d : ℕ)
    (hits : ∀ x, A x → old x ⊆ S ∧ fresh x ⊆ T ∧ d ≤ (old x).card + (fresh x).card)
    (B : Finset I → Finset J → X → Prop)
    (sub : ∀ x, A x → ∀ U ⊆ old x, ∀ V ⊆ fresh x, B U V x) :
    probability A * 5^d ≤
      ∑ U ∈ S.powerset, ∑ V ∈ T.powerset, (4:ℚ)^U.card * 4^V.card * probability (B U V) := by
  let F := fun (x : X) (U : Finset I) (V : Finset J) =>
    (4:ℚ)^U.card * 4^V.card * Masks.ind (B U V x)
  have pos (x : X) (U : Finset I) (V : Finset J) : 0 ≤ F x U V := by
    unfold F Masks.ind
    split <;> positivity
  have h : avg (fun x => Masks.ind (A x) * 5^d) ≤
      avg (fun x => ∑ U ∈ S.powerset, ∑ V ∈ T.powerset, F x U V) := by
    apply avgMono
    intro x
    by_cases ax : A x
    · obtain ⟨a,b,c⟩ := hits x ax
      simp only [Masks.ind,if_pos ax,one_mul]
      refine (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5) c).trans ?_
      rw [pow_add,← subsetSum,← subsetSum,sum_mul]
      have ga : (old x).powerset ⊆ S.powerset :=
        fun u hu => mem_powerset.mpr ((mem_powerset.mp hu).trans a)
      have gb : (fresh x).powerset ⊆ T.powerset :=
        fun v hv => mem_powerset.mpr ((mem_powerset.mp hv).trans b)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ga
        (fun U _ _ => sum_nonneg (fun V _ => pos x U V)))
      refine sum_le_sum fun U hu => ?_
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg gb (fun V _ _ => pos x U V))
      refine sum_le_sum fun V hv => ?_
      simp only [F,Masks.ind,if_pos (sub x ax U (mem_powerset.mp hu) V (mem_powerset.mp hv)),mul_one,le_refl]
    simp only [Masks.ind,if_neg ax,zero_mul]
    exact sum_nonneg fun U _ => sum_nonneg fun V _ => pos x U V
  rw [meanOver S.powerset (fun x U => ∑ V ∈ T.powerset, F x U V)] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold probability avg
    rw [div_mul_eq_mul_div,sum_mul]
  refine sum_congr rfl fun U _ => ?_
  rw [meanOver T.powerset (fun x V => F x U V)]
  refine sum_congr rfl fun V _ => ?_
  unfold F probability avg
  rw [← mul_sum,mul_div_assoc]
end Tilt
end
noncomputable section
open Finset Contacts Batch
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace Tilt
variable {X I J : Type} [Fintype X]

def binomial (m : ℕ) (f : ℕ → ℚ) :=
  ∑ r ∈ range (m+1), (m.choose r : ℚ) * (4^r * f r)

theorem collect (S : Finset I) (T : Finset J) (rate : I → ℚ) (f : ℕ → ℚ) :
    (∑ U ∈ S.powerset, ∑ V ∈ T.powerset, (4:ℚ)^U.card * 4^V.card *
      ((∏ a ∈ U, rate a) * f V.card)) =
    (∏ a ∈ S, (1 + 4*rate a)) * binomial T.card f := by
  have h : binomial T.card f = ∑ V ∈ T.powerset, (4:ℚ)^V.card * f V.card := by
    rw [sum_powerset_apply_card (fun r => (4:ℚ)^r * f r)]
    simp only [binomial,nsmul_eq_mul]
  rw [h,prod_one_add,sum_mul]
  apply sum_congr rfl
  intro U _
  rw [prod_mul_distrib,prod_const,mul_sum]
  exact sum_congr rfl fun V _ => by ring

theorem envelope (A : X → Prop) (S : Finset I) (T : Finset J)
    (old : X → Finset I) (fresh : X → Finset J) (d : ℕ)
    (hits : ∀ x, A x → old x ⊆ S ∧ fresh x ⊆ T ∧ d ≤ (old x).card + (fresh x).card)
    (B : Finset I → Finset J → X → Prop)
    (sub : ∀ x, A x → ∀ U ⊆ old x, ∀ V ⊆ fresh x, B U V x)
    (rate : I → ℚ) (f : ℕ → ℚ)
    (cost : ∀ U ⊆ S, ∀ V ⊆ T, probability (B U V) ≤ (∏ a ∈ U, rate a) * f V.card) :
    probability A ≤ (∏ a ∈ S, (1 + 4*rate a)) * binomial T.card f / 5^d := by
  rw [le_div_iff₀ (by positivity : (0:ℚ)<5^d),← collect S T rate f]
  refine (splitMoment A S T old fresh d hits B sub).trans ?_
  exact sum_le_sum fun U hu => sum_le_sum fun V hv =>
    mul_le_mul_of_nonneg_left (cost U (mem_powerset.mp hu) V (mem_powerset.mp hv)) (by positivity)
end Tilt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges
