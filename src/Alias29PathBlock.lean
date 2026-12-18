import Alias29Paths
import Alias29Conditional
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {H I : Type} [Fintype H] [Fintype I] {μ : RateAudit.Law I}
variable (p : Tapes H) (u : H → ℕ → ℕ) (fallback : Word44 → ℕ → Bool)
variable (a : GuardData μ p) (x : Word44 → ℚ) (hx : ∀ r, 0 ≤ x r)
variable (hq : 0 < Fintype.card H) (extra : I → ℚ) (he : ∀ i, 0 ≤ extra i)
def build (hx : ∀ r, 0 ≤ x r) (hq : 0 < Fintype.card H) (he : ∀ i, 0 ≤ extra i) : Block where
  H := H
  I := I
  hq := hq
  μ := μ
  t := p
  pre := localPrefix p u fallback a x hx
  extra := extra
  extraPos := he

def linear (r : Word44) :=
  x r * (∏ b ∈ range 11, ((targets p u r b).card:ℚ) / radix b) * a.m r

theorem both :
    let b := build p u fallback a x extra hx hq he
    b.repair + min b.direct b.first ≤
      μ.ev extra + min (∑ r, replay p u fallback a x r) (∑ r, linear p u a x r) ∧
    b.repair + b.first = μ.ev extra + ∑ r, linear p u a x r := by
  intro b
  have f : b.first = ∑ r, linear p u a x r := by
    apply sum_congr rfl
    intro r _
    change x r * Lanes.mass (frames p u fallback r) * a.m r = _
    rw [fraction]
    rfl
  rw [f]
  exact ⟨add_le_add le_rfl (min_le_min (sum_le_sum fun r _ => bound p u fallback a x hx r) le_rfl), rfl⟩
#print axioms both
end
end Short2755.Primary.RootGame.Alias29.Paths
