import Uniform2752InteriorJointActiveRoots
import Uniform2752InteriorHistoryMatch

/-! JointDiscountedMass2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates RootElim BandOrder Sieve.Large.Direct
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
variable {ι Ω Λ : Type} [Fintype ι] [Fintype Λ] {L : Layout ι}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {A R : Finset Slot} {f : Frame} {triple : Bool}
    {fee early late : ℚ} {live : ι → Prop} {a c e : ℕ} {p b : ι → ℚ}

theorem discountedMass (h : Cert K P I v) (first : L.first.val = I.j)
    (flags : Slot → Fin 8) (hu : 0 < K.u) (hc : 0 < K.cost) (n : Slot → ℕ) (d : ι → ℕ)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (pos : ∀ x, 0 ≤ p x)
    (dummy : ∀ t ∉ A ∪ R, ∀ x ∈ L.model.sitesOf t, L.donor x = 1)
    (sel : ∀ t ∈ A ∪ R, ∀ J ⊆ L.model.sitesOf t,
      ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, p s / 2048 ≤
        ((readSlot K P I t (flags t)).fee : ℚ)/K.cost * ∏ x ∈ J, L.donor x)
    (empty : ∀ t ∈ A ∪ R, ∅ ∈ L.model.Mon t → L.model.κ t ∅ = 0)
    (cost : ∀ t ∈ A ∪ R, ∀ y, L.model.root y = some t →
      p y ≤ (site K I (v.take t.val) (L.atSite y).role.date (t.val/4) (flags t).val false : ℚ)/K.u)
    (cut : ∀ t ∈ A ∪ R, ∀ y, L.model.root y = some t → n t ≤ d y)
    (eq : f.t = L.first) (pay : f.Payment L R triple fee (firstPrice early late c e))
    (b0 : ∀ y, 0 ≤ b y) (f0 : 0 ≤ fee) (dead : ∀ y, ¬live y → b y = 0)
    (budget : ∀ y, live y → b y + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ p y - d y)
    (rank : ι → ℕ)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (markers : ∀ m ∈ L.model.Mon L.first, ∀ y ∈ m, live y →
      p y ≤ (if (L.atSite y).role.date ≤ a+10 then early else late) ∧
      (if (L.atSite y).role.date ≤ a+10 then c else c-e) + rank y ≤ d y)
    (D : (L.model.prune live).Histories (A ∪ insert L.first R) Ω Λ)
    (fallback : Λ) (prefixes : D.Prefix b) (w : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ w x y ∧ w x y ≤ (D.src x).charge y + D.base x y) :
    let H := fun i => ((readSlot K P I i (flags i)).excluding K.u (n i) : ℚ)/K.cost
    D.mass w ≤ (∏ t ∈ A, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ L.model.Y, max (p y - d y) 0 / 2048)) := by
  intro H
  have off : L.first ∉ A ∪ R := fun mem => (mem_union.mp mem).elim
    (fun hA => lt_irrefl _ (left _ hA)) (fun hR => lt_irrefl _ (right _ hR))
  let Q := fun y => max (p y - d y) 0
  have drop := activeDiscount (q := Q) h first off flags hu hc n d empty cost
    (fun t ht y hy => ⟨cut t ht y hy,le_rfl⟩)
  have hyp := activeHyp (L := L) (fun i => ((readSlot K P I i (flags i)).fee : ℚ)/K.cost)
    pos dummy sel
  have bound := Frame.discounted eq pay hyp (fun y => le_max_right _ _)
    (fun y => max_le (sub_le_self _ (Nat.cast_nonneg _)) (pos y)) drop left right b0 f0 dead
    d (fun y => le_max_left _ _) budget rank number markers D fallback prefixes w hit
  rw [activeProduct (L := L) (p := p) H A (show A ⊆ A ∪ R from subset_union_left),
      activeProduct (L := L) (p := p) H R (show R ⊆ A ∪ R from subset_union_right)] at bound
  exact bound

#print axioms discountedMass
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
