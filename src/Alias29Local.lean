import Alias29Guard
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment
noncomputable section
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

variable {I H : Type} [Fintype I] [Fintype H]
abbrev Word44 := Route 44
/-- Inputs before revealing the terminal ranks and directions. The guard
observations on different words can be arbitrarily correlated. -/
structure Prefix (μ : Law I) (t : Tapes H) where
  x : Word44 → ℚ
  g : Word44 → I → ℚ
  m : Word44 → ℚ
  d : Word44 → ℚ
  e : Word44 → ℕ
  pos : ∀ j, 0 ≤ x j
  obs : ∀ j i, 0 ≤ g j i
  first : ∀ j, μ.ev (g j) ≤ m j
  power : ∀ j, full t j → activations t j ≤ e j
  second : ∀ j, full t j →
    (μ.ev fun i => (g j i)^2) * ((Fintype.card H:ℚ)*2^e j / finalCount t j) /
      (4*width) ≤ d j

namespace Prefix
variable {μ : Law I} {t : Tapes H} (p : Prefix μ t)
def unit (w : Word44) : ℚ := (Fintype.card H:ℚ)*2^p.e w / finalCount t w
def retain (w : Word44) : ℚ :=
  if full t w then keep (p.m w) (p.d w) (p.x w) else 0
def bound (w : Word44) : ℚ :=
  if full t w then quote (p.m w) (p.d w) (p.x w) else p.x w * p.m w
def localCost (w : Word44) := guardCost (p.g w) (p.unit w) (p.x w) (p.retain w)
theorem price (w : Word44) :
    (∀ i, p.retain w * p.g w i ≤ p.x w * p.g w i) ∧
    μ.ev (p.localCost w) ≤ p.bound w := by
  unfold localCost retain bound
  by_cases h : full t w
  · rw [if_pos h,if_pos h]
    have g := guardChoice μ (p.g w) (p.unit w) (p.x w) (p.m w) (p.d w)
      (p.obs w) (by unfold unit; positivity) (p.pos w) (p.first w) (p.second w h)
    exact ⟨fun i => (g.1 i).2,g.2⟩
  rw [if_neg h,if_neg h,integrate]
  constructor
  · intro i
    rw [zero_mul]
    exact mul_nonneg (p.pos w) (p.obs w i)
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left (p.first w) (p.pos w)

def amount (extra : I → ℚ) (i : I) := extra i + ∑ j, p.x j * p.g j i

theorem averaged (hq : 0 < Fintype.card H) (extra : I → ℚ) (he : ∀ i, 0 ≤ extra i) :
    μ.ev (fun i => fee width (p.amount extra i)) ≤ μ.ev extra + ∑ w, p.bound w := by
  have point (i : I) : fee width (p.amount extra i) ≤ extra i + ∑ w, p.localCost w i := by
    let y := fun w => p.retain w * p.g w i
    have sub : ∑ w, y w ≤ p.amount extra i :=
      (sum_le_sum fun w _ => (p.price w).1 i).trans (le_add_of_nonneg_left (he i))
    have zero : ∀ w, ¬full t w → y w = 0 := by
      intro w h
      simp [y,retain,h]
    apply (actual t hq y p.e zero sub p.power).dominates.trans
    change p.amount extra i - ∑ w, y w + ∑ w, (y w)^2 * p.unit w / (4*width) ≤ _
    unfold localCost guardCost amount
    rw [sum_add_distrib,sum_sub_distrib]
    dsimp [y]
    exact le_of_eq (by ring)
  apply (RootGame.mono μ point).trans
  rw [RootGame.add,interchange μ p.localCost]
  exact add_le_add le_rfl (sum_le_sum fun w _ => (p.price w).2)
#print axioms averaged
end Prefix
end
end Short2755.Primary.RootGame.Alias29
