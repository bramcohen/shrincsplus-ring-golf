import Uniform2752LargeFirstTrialSites

/-! The near label can be recovered from the selected marker. It
requires no independent request in the chronological list. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {q h : ℕ} {L Y Z : Type} [Fintype L] [Fintype Y]
    (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (δ : Fin h → Shift)
    (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)
    (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker)

abbrev Joint (h : ℕ) (L Y : Type) :=
  TrialRow k q h L Y × (↥(trialSites k j r M xs m) → Fin q) ×
    (Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q)

abbrev Keys (h : ℕ) (Z : Type) :=
  Contacts.Sieve.Small.Pick xs (List.ofFn a) ⊕ ↥(trialSites k j r M xs m) ⊕ Fin h ⊕ Z

variable (get : Y → Z → Fin q)

def keyName (i : Joint P k j r M xs m a h L Y) :
    Keys P k j r M xs m a h Z → Fin q :=
  Sum.elim i.2.2 (Sum.elim i.2.1 (Sum.elim i.1.2.2.1 (get i.1.2.2.2)))

theorem recover_keys (inj : Function.Injective get)
    (unique : ∀ v w l l' e, hitMarker P k j r keep xs a v l e →
      hitMarker P k j r keep xs a w l' e → l = l')
    (i : Joint P k j r M xs m a h L Y)
    (hi : i ∈ jointRecords P k j t S δ r M names live keep xs m a)
    (j' : Joint P k j r M xs m a h L Y)
    (hj : j' ∈ jointRecords P k j t S δ r M names live keep xs m a)
    (tapes : i.1.1 = j'.1.1)
    (same : ∀ z, keyName P k j r M xs m a get i z = keyName P k j r M xs m a get j' z) :
    i = j' := by
  have marks : i.2.2 = j'.2.2 := by
    apply Function.Embedding.ext
    intro z
    exact same (.inl z)
  have m₁ := (mem_filter.mp hi).2.2
  have m₂ := (mem_filter.mp hj).2.2
  rw [marks] at m₁
  refine Prod.ext (Prod.ext tapes (Prod.ext (unique _ _ _ _ _ m₁ m₂)
    (Prod.ext ?_ (inj ?_)))) (Prod.ext ?_ marks)
  · exact funext fun z => same (.inr (.inr (.inl z)))
  · exact funext fun z => same (.inr (.inr (.inr z)))
  exact funext fun z => same (.inr (.inl z))

theorem near_unique (d : Fin 6) (en : Enumerated xs) (tag : nearTag xs = d.val+1)
    (v w : Draws k q) (l l' : Fin q)
    (e : Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q)
    (h₁ : hitMarker P k j r (nearTest d) xs a v l e)
    (h₂ : hitMarker P k j r (nearTest d) xs a w l' e) : l = l' :=
  (fixed_name P k j r xs a e d en tag l v h₁).symm.trans
    (fixed_name P k j r xs a e d en tag l' w h₂)

#print axioms recover_keys
#print axioms near_unique
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
