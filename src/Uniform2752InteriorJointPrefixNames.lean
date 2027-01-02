import Uniform2752InteriorJointPrefixRank
import Uniform2752InteriorHistoryReplay

/-! JointPrefixNames2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset Labels.Replay
set_option autoImplicit false
variable {ι Λ τ Ω : Type} [DecidableEq Λ]

def tokenName (key : τ → Λ ⊕ ι) (f : ι → Λ) (p : τ) := Sum.elim id f (key p)

def PastKeys (S : Finset ι) (rank : ι → ℕ) (y : ι) (P : Finset τ) (key : τ → Λ ⊕ ι) :=
  ∀ p ∈ P, ∀ x, key p = Sum.inr x → x ∈ S ∧ rank x < rank y

theorem pastImage {S : Finset ι} {rank : ι → ℕ} {y : ι} {P : Finset τ}
    {key : τ → Λ ⊕ ι} {f g : ι → Λ}
    (past : PastKeys S rank y P key) (eq : agrees S rank y f g) :
    P.image (tokenName key f) = P.image (tokenName key g) := by
  apply Finset.image_congr
  intro p hp
  unfold tokenName
  cases h : key p with
  | inl l => rfl
  | inr x =>
    obtain ⟨hx,lt⟩ := past p hp x h
    exact eq x hx lt

theorem prefixAvoid {S : Finset ι} {rank : ι → ℕ} {y : ι} {P : Finset τ}
    {key : τ → Λ ⊕ ι} {f : ι → Λ} (labs : Ω → ι → Λ) (d : ℕ)
    (past : PastKeys S rank y P key) (count : d ≤ P.card)
    (live : ∃ z, agrees S rank y f (labs z) ∧ Set.InjOn (tokenName key (labs z)) ↑P)
    (avoid : ∀ z, agrees S rank y f (labs z) →
      ∀ p ∈ P, tokenName key (labs z) p ≠ labs z y) :
    d ≤ (P.image (tokenName key f)).card ∧
      ∀ z, agrees S rank y f (labs z) → labs z y ∉ P.image (tokenName key f) := by
  constructor
  · obtain ⟨z,hz,inj⟩ := live
    rw [pastImage past hz,Finset.card_image_of_injOn inj]
    exact count
  intro z hz
  rw [pastImage past hz]
  intro mem
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp mem
  exact avoid z hz p hp e

theorem endKeys {S : Finset ι} {y : ι} {P : Finset τ} {key : τ → Λ ⊕ ι}
    (r : ι → Record Λ) (tie : ι → ℕ) (j N t : ℕ)
    (bound : ∀ x ∈ S, tie x < N)
    (site : (r y).slot = some t) (late : j < t) (start : t ≤ (r y).date)
    (born : ∀ p ∈ P, ∀ x, key p = Sum.inr x →
      x ∈ S ∧ (r x).slot = none ∧ (r x).date < 4*(t/4)+4) :
    PastKeys S (fun x => ordinal j N (r x) (tie x)) y P key := by
  intro p hp x e
  obtain ⟨hx,b,lt⟩ := born p hp x e
  exact ⟨hx,blockLt (bound x hx) b site late start lt⟩

#print axioms pastImage
#print axioms prefixAvoid
#print axioms endKeys
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
