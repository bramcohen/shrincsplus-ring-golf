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

variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ}

/-- Histories are identified by their terms and labels on present sites.
The local probability may be smaller than the capped and excess sum. -/
theorem Assignment.contact_sum (a : M.Assignment I b Λ) (h : M.Hyp H P)
    (W : Finset Ω) (p : Ω → M.Plan I) (s : ∀ x, (p x).Sources)
    (base prob : Ω → ι → ℚ) (pos : ∀ x ∈ W, ∀ y, 0 ≤ base x y)
    (hit : ∀ x ∈ W, ∀ y ∈ (p x).present, 0 ≤ prob x y ∧ prob x y ≤ (s x).charge y + base x y)
    (fallback : Λ) (label : Ω → ι → Λ)
    (unique : ∀ x ∈ W, ∀ y ∈ W, (p x).terms = (p y).terms →
      (∀ j ∈ (p x).present, label x j = label y j) → x = y)
    (step : ∀ x ∈ W, ∀ A ⊆ (s x).heads, ∀ c, c = (s x).config A → ∀ hc : M.ok I c,
      Assignment.FitsList a c hc (a.encode fallback label c x) A (base x)) :
    ∑ x ∈ W, (∏ t ∈ I, M.κ t ((p x).terms t)) *
      ∏ y ∈ (p x).present, prob x y ≤ M.total I b := by
  have q0 : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨fallback⟩
  refine le_trans (sum_le_sum fun x hx => ?_) (a.paid h W p s base pos q0
    (a.encode fallback label) (a.encode_inj W p s fallback label unique) step)
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun y hy => (hit x hx y hy).1) (fun y hy => (hit x hx y hy).2))
    (prod_nonneg fun t _ => h.κ0 t _)

#print axioms RankedFee.sweep
#print axioms Assignment.contact_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
