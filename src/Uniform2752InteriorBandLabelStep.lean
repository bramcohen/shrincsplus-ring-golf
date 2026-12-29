import Uniform2752InteriorBandFreshBasic
import Uniform2752InteriorBandLabels

/-! Nonhead assignment at a live site. Fresh and released
labels use one common cap. The exit allowance is separate from
the deduction for unavailable labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates
set_option autoImplicit false

variable {Λ : Type} [Fintype Λ]

def rate (u w s z : ℕ) : ℚ :=
  2048 * ((ownerPairs u w (2^s) z).card : ℚ) / (((u-1)*2^s : ℕ) : ℚ)

theorem live_step {u q s : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (card : Fintype.card Λ = q)
    (live : 1024 < u * 2^s) {w z : ℕ} (hw : w < u) (hz : z < 2049)
    {f base exits : Λ → ℚ} {A : ℚ} {d : ℕ} {E : Finset Λ} (enough : d ≤ E.card)
    (pos : ∀ x, 0 ≤ base x) (cost : ∀ x, base x ≤ 1 ∨ base x ≤ rate u w s z)
    (forbidden : ∀ x ∈ E, base x = 0) (allow : ∑ x, exits x ≤ A)
    (each : ∀ x, f x ≤ (base x + exits x) / 2048) :
    StepBound f ((max (value (basic u q s) - d) 0 + A) / 2048) := by
  refine Or.inr (Or.inr ⟨2048,value (basic u q s),A,d,E,base,exits,by norm_num,?_,
    enough,pos,?_,forbidden,allow,each,le_rfl⟩)
  · rw [card,basic_max hu live]
    exact le_max_left _ _
  intro x
  rw [card]
  refine le_trans ?_ (fresh_cap hu hq live hw hz)
  exact (cost x).elim (fun a => a.trans (le_max_left _ _)) (fun a => a.trans (le_max_right _ _))

theorem forced_step (x : Λ) {f : Λ → ℚ} (bound : f x ≤ 1)
    (only : ∀ y, y ≠ x → f y = 0) : StepBound f 1 := Or.inl ⟨x,bound,only⟩

#print axioms live_step
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
