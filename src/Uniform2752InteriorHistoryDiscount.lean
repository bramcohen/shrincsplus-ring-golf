import Uniform2752InteriorHistoryMatch
import Uniform2752InteriorHistoryTransport

/-! Apply selection discounts and derive the first-marker falling cap
from a single directional site inequality on live sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim BandOrder
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι Ω Λ : Type} [Fintype ι] [Fintype Λ] {f : Frame} {L : Layout ι}
    {A R : Finset Slot} {H H' : Slot → ℚ} {P Q b : ι → ℚ}
    {triple : Bool} {fee early late : ℚ} {live : ι → Prop} {a c e : ℕ}

theorem discounted (eq : f.t = L.first)
    (pay : f.Payment L R triple fee (firstPrice early late c e))
    (h : L.model.Hyp H P) (q0 : ∀ y, 0 ≤ Q y) (le : ∀ y, Q y ≤ P y)
    (drop : ∀ t, L.model.Discount H H' P Q t)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (b0 : ∀ y, 0 ≤ b y) (f0 : 0 ≤ fee) (dead : ∀ y, ¬live y → b y = 0)
    (d : ι → ℕ) (price : ∀ y, P y - d y ≤ Q y)
    (budget : ∀ y, live y → b y + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ P y - d y)
    (rank : ι → ℕ)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (markers : ∀ m ∈ L.model.Mon L.first, ∀ y ∈ m, live y →
      P y ≤ (if (L.atSite y).role.date ≤ a+10 then early else late) ∧
      (if (L.atSite y).role.date ≤ a+10 then c else c-e) + rank y ≤ d y)
    (D : (L.model.prune live).Histories (A ∪ insert L.first R) Ω Λ)
    (fallback : Λ) (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ R, H' t) * ∏ y ∈ L.model.Y, Q y / 2048)) := by
  refine matching eq pay (h.discount q0 le drop) left right b0 f0
    (fun y hy => ⟨dead y hy,q0 y⟩) (fun y hy => (budget y hy).trans (price y))
    rank number ?_ D fallback prefixes p hit
  intro m hm y hy alive
  obtain ⟨bound,deduction⟩ := markers m hm y hy alive
  have nn : 0 ≤ (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) := by
    split
    · exact quote_nonneg _ _ _
    · exact le_rfl
  have rest : 0 ≤ ∑ t ∈ R, L.model.Δ t y :=
    sum_nonneg fun t _ => Model.Δ_nonneg h t y
  have paid := (le_add_of_nonneg_right nn).trans
    ((le_add_of_nonneg_right rest).trans (budget y alive))
  exact (paid.trans (sub_le_sub_left (Nat.cast_le.mpr deduction) _)).trans
    ((le_max_left _ _).trans (first_price bound))

#print axioms discounted
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
