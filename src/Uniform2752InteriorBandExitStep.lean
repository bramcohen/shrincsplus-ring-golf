import Uniform2752InteriorBandExitPiece
import Uniform2752InteriorBandLabelStep

/-! Charge at most one exit excess per label. The last exit is
read from the prefix, before choosing this contact's label. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset Uniform2752InteriorBandRates
noncomputable section
set_option autoImplicit false

def surcharge (s z : ℕ) : Option (ℕ × ℕ) → ℚ
  | none => 0
  | some (x,t) => max (exitCost x t s z - 1) 0

variable {Λ : Type} [Fintype Λ]

theorem exit_sum (I : Inputs) (k : Fin 3) (width : I.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun b => (E b).card) ≤ I.e)
    (s z : ℕ) (g : Bool) (hs : s ≤ 45) (guard : g = true → s = 44)
    (last : Λ → Option (ℕ × ℕ))
    (record : ∀ l x t, last l = some (x,t) → ∀ b : Fin 9, t / 4 = b.val → l ∈ E b)
    (sep : ∀ l x t, last l = some (x,t) → reaches x (s-(t+1)) z →
      (if g then 9 else 10) ≤ s-(t+1)) :
    ∑ l, surcharge s z (last l) ≤ (extra I s g : ℚ) := by
  refine exit_allowance I k width E limit s g hs guard _ ?_ ?_
  · intro l nz
    cases e : last l with
    | none => simp [e,surcharge] at nz
    | some p =>
      obtain ⟨x,t⟩ := p
      have big : 1 < exitCost x t s z := by
        by_contra! no
        exact nz (by rw [e,surcharge,max_eq_right (sub_nonpos.mpr no)])
      exact ⟨t,(cost_support (sep l x t e) big).1,record l x t e⟩
  intro l
  cases e : last l with
  | none => cases g <;> simp [surcharge]
  | some p =>
    obtain ⟨x,t⟩ := p
    rw [surcharge]
    by_cases big : 1 < exitCost x t s z
    · have bound := (cost_support (sep l x t e) big).2
      cases g <;> norm_num at bound ⊢ <;> linarith
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp big))]
    cases g <;> norm_num

#print axioms exit_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
