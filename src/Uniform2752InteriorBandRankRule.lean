import Uniform2752InteriorBandRankPrefix

/-! Site rates that depend only on earlier labels induce a
finite assignment order. A zero weight may prune dead prefixes. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι Λ : Type} [Fintype Λ]

structure Rule (S : Finset ι) (cost : ι → ℚ) (Λ : Type) [Fintype Λ] where
  rank : ι → ℕ
  unique : Set.InjOn rank S
  rate : ι → (ι → Λ) → Λ → ℚ
  localRate : ∀ x ∈ S, ∀ f g, (∀ y ∈ S, rank y < rank x → f y = g y) → rate x f = rate x g
  pos : ∀ x ∈ S, ∀ f a, 0 ≤ rate x f a
  price : ∀ x ∈ S, 0 ≤ cost x
  step : ∀ x ∈ S, ∀ f, StepBound (rate x f) (cost x)

namespace Rule
variable {S : Finset ι} {cost : ι → ℚ} (r : Rule S cost Λ) (fallback : Λ)

def sites := enumerate S r.rank r.unique

def order : Order Λ where
  length := S.card
  w := fun k p => if h : k < S.card then
    r.rate (r.sites ⟨k,h⟩).val (extend r.sites fallback p) else fun _ => 0
  c := fun k => if h : k < S.card then cost (r.sites ⟨k,h⟩).val else 0

theorem valid : (r.order fallback).Valid := by
  constructor
  · intro k hk p a
    change k < S.card at hk
    simp only [order,dif_pos hk]
    exact r.pos _ (r.sites ⟨k,hk⟩).property _ _
  constructor
  · intro k hk
    change k < S.card at hk
    simp only [order,dif_pos hk]
    exact r.price _ (r.sites ⟨k,hk⟩).property
  intro k hk p _
  change k < S.card at hk
  simp only [order,dif_pos hk]
  exact r.step _ (r.sites ⟨k,hk⟩).property _

theorem actual (f : ι → Λ) (i : Fin S.card) :
    (r.order fallback).w i.val (pre (fun j => f (r.sites j).val) i.val i.isLt.le) =
      r.rate (r.sites i).val f := by
  simp only [order,dif_pos i.isLt]
  exact r.localRate _ (r.sites i).property _ _ (prefix_agrees r.rank r.unique fallback f i)

#print axioms actual
#print axioms valid
end Rule
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
