import Uniform2754ChainPrefixProofOpenTilt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges
open Finset Contacts Batch
open scoped Classical
noncomputable section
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
#print axioms envelope
end Tilt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.GapEdges
