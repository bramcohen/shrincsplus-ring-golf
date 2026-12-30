import Uniform2752InteriorHistoryLocal

/-! Supply the common exit allowance for the prefix. Only one
label may have a separate immediate exit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {Λ : Type} [Fintype Λ]

theorem allowance (I : Inputs) (k : Fin 3) (width : I.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun b => (E b).card) ≤ I.e)
    (s z : ℕ) (g triple : Bool) (hs : s ≤ 45) (guard : g = true → s = 44)
    (last separate : Λ → Exit)
    (record : ∀ l x t, last l = some (x,t) → ∀ b : Fin 9, t / 4 = b.val → l ∈ E b)
    (sep : ∀ l x t, last l = some (x,t) → reaches x (s-(t+1)) z →
      (if g then 9 else 10) ≤ s-(t+1))
    (hj : I.j ≤ 27) (l₀ : Λ) (only : ∀ l, l ≠ l₀ → separate l = none)
    (near : ∀ x t, separate l₀ = some (x,t) →
      ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = I.j+i+1 ∧
        (reaches x (s-(I.j+i+2)) z → (if g then 9 else 10) ≤ s-(I.j+i+2))) :
    ∑ l, (surcharge s z (last l) + surcharge s z (separate l)) ≤
      (extra I s g : ℚ) + exitUnit triple (s-I.j) := by
  refine extra_sum (exit_sum I k width E limit s z g hs guard last record sep) l₀ ?_ ?_
  · intro l ne
    rw [only l ne,surcharge]
  · cases eq : separate l₀ with
    | none =>
      rw [surcharge]
      unfold exitUnit
      split <;> norm_num
    | some p =>
      obtain ⟨x,t⟩ := p
      obtain ⟨i,age,short,rfl,fit⟩ := near x t eq
      exact single_exit hj age short guard fit

#print axioms allowance
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
