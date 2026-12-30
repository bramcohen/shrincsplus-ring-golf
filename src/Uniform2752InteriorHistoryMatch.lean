import Uniform2752InteriorHistoryLinks
import Uniform2752InteriorHistoryWindow

/-! Match the positive contact product, then eliminate the first
root. Dead sites require only a bound on their base. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}


open Labels
namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ)

structure Prefix (b : ι → ℚ) where
  rank : (ρ → Conf ι) → ι → ℕ
  inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c)
  last : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
    rank c ((D.src z.val.1).tail y) < rank c y ∧
    D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y
  nonhead : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
    ∀ f, (∃ z : D.Ext c, Replay.agrees (M.U I c) (rank c) y f (D.labs c z)) →
    ∃ w, Replay.Budget (M.U I c) (rank c) (M.basic I b c) (D.labs c) (D.need c) y f w

def mass (p : Ω → ι → ℚ) :=
  ∑ x ∈ D.W, (∏ t ∈ I, M.κ t ((D.plan x).terms t)) *
    ∏ y ∈ (D.plan x).present, p x y

theorem compare (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ M.total I b := by
  refine le_trans ?_ (D.bound fallback h b0 prefixes.rank prefixes.inj prefixes.last prefixes.nonhead)
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (prod_le_prod (fun y hy => (hit x hx y hy).1) (fun y hy => (hit x hx y hy).2))
    (prod_nonneg fun t _ => h.κ0 t _)

#print axioms compare
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι Ω Λ : Type} [Fintype ι] [Fintype Λ] {f : Frame} {L : Layout ι}
    {A R : Finset Slot} {H : Slot → ℚ} {P b : ι → ℚ}
    {triple : Bool} {fee r : ℚ} {live : ι → Prop}

theorem matching (eq : f.t = L.first) (pay : f.Payment L R triple fee r)
    (h : L.model.Hyp H P) (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (b0 : ∀ y, 0 ≤ b y) (f0 : 0 ≤ fee)
    (dead : ∀ y, ¬live y → b y = 0 ∧ 0 ≤ P y)
    (budget : ∀ y, live y → b y + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ P y)
    (rank : ι → ℕ)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (cap : ∀ m ∈ L.model.Mon L.first, ∀ y ∈ m, live y →
      b y + (∑ t ∈ A, L.model.Δ t y) ≤ max (r - rank y) 0)
    (D : (L.model.prune live).Histories (A ∪ insert L.first R) Ω Λ)
    (fallback : Λ) (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ (∏ t ∈ A, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ L.model.Y, P y / 2048)) := by
  refine (D.compare fallback (h.prune live) b0 prefixes p hit).trans
    ((payment_cut eq pay live).sweep (h.prune live) left right b0 ?_ f0 ?_ number ?_)
  · intro y
    unfold Model.cutQuote
    split
    · exact quote_nonneg _ _ _
    · exact le_rfl
  · intro y
    by_cases hy : live y
    · simpa [Model.prune_delta,Model.cutQuote,hy] using budget y hy
    · simpa [Model.prune_delta,Model.cutQuote,hy,(dead y hy).1] using (dead y hy).2
  · intro m hm y hy
    by_cases ly : live y
    · simpa [Model.prune_delta,ly] using cap m hm y hy ly
    · simp only [Model.prune_delta,if_neg ly,sum_const_zero,(dead y ly).1,add_zero]
      exact le_max_right _ _

#print axioms matching
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
