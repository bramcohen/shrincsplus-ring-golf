import Uniform2752InteriorHistoryCut
import Uniform2752InteriorBandMatchPaid
import Uniform2752InteriorBandDiscount

/-! Apply the staged elimination directly to a history sum. The falling
cap is required only on first monomials. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

variable {L R : Finset ρ} {b direct : ι → ℚ} {r fee : ℚ} {rank : ι → ℕ}

theorem RankedFee.sweep (pay : M.RankedFee v R r fee direct) (h : M.Hyp H P)
    (left : ∀ t ∈ L, t < v) (right : ∀ t ∈ R, v < t)
    (b0 : ∀ y, 0 ≤ b y) (d0 : ∀ y, 0 ≤ direct y) (f0 : 0 ≤ fee)
    (budget : ∀ y, b y + (∑ t ∈ L, M.Δ t y) + direct y + (∑ t ∈ R, M.Δ t y) ≤ P y)
    (number : ∀ m ∈ M.Mon v, Set.BijOn rank m (range m.card))
    (cap : ∀ m ∈ M.Mon v, ∀ y ∈ m, b y + (∑ t ∈ L, M.Δ t y) ≤ max (r - rank y) 0) :
    M.total (L ∪ insert v R) b ≤ (∏ t ∈ L, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ M.Y, P y / M.B)) := by
  refine staged h L R left right b direct fee b0 d0 f0 budget ?_
  intro c ok
  exact of_ranked h
    (fun s => add_nonneg (b0 s) (sum_nonneg fun t _ => Δ_nonneg h t s))
    (fun cv hc => number _ (mem_filter.mp hc).2.1.1)
    (fun cv hc => cap _ (mem_filter.mp hc).2.1.1) (pay c ok)

#print axioms RankedFee.sweep
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
