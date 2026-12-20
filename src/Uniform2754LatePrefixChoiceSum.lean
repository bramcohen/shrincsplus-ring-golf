import Uniform2754LatePrefixOptions

/-! A single comparison for the full list of physical choices.
The thinning denominator can be taken outside the remaining average. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

theorem choices_bound (inv : Inventory r t s B d) (a : Bool)
    (price : Price) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z) (source : State)
    (eq : source.reset r t = s)
    (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (μ : Fin n → ℕ) (marks : s.marks.active = l.map μ) (size : s.center = K.card) :
    probability (history H) * (1/2)^K.card *
      ((physicalChoices a r t s B d K).map (Choice.cost a r t s d μ l price f)).sum ≤
      probability (history H) * step price r t f source := by
  rw [←physical_step price r f source s eq H K hi ready false l hl sub μ marks size,
    physicalChoices,sum_bind,sum_plan,mul_sum]
  apply sum_le_sum
  intro S _
  rw [prescribe_prob H K hi ready]
  exact mul_le_mul_of_nonneg_left (options_bound a inv S μ l hl price f nn)
    (mul_nonneg (probNN _) (by positivity))

#print axioms choices_bound
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
