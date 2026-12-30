import Uniform2752InteriorParamPrefix

/-! Pass from actual positive transitions to one assignment, retaining
the actual matching contribution at every selected head. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

open Uniform2752InteriorBandRates

theorem liveRate (u q s : ℕ) (hu : 2 ≤ u) (date : 1024 < u * 2^s) :
    (q : ℚ) ≤ value (Uniform2752InteriorBandRates.basic u q s) := by
  rw [Fresh.basic_max hu date]
  exact le_max_left _ _

theorem toAssignment {H : ρ → ℚ} {P : ι → ℚ}
    (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (g : D.Geometry b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    ∃ a : M.Assignment I b Λ, D.mass p ≤ a.amount := by
  let r := D.toPrefix g
  have live : ∀ c, M.ok I c → Replay.Live (M.U I c) (r.rank c) (M.basic I b c)
      (D.labs c) (D.need c) := by
    intro c ok y hy f ext
    by_cases free : ∀ t ∈ I, (c t).2 y = none
    · exact r.nonhead c ok y hy free f ext
    obtain ⟨z,_⟩ := ext
    exact D.forced_at ok (D.linked_of_last z (r.last c ok)) y f free
  obtain ⟨a,ha⟩ := D.replay fallback h b0 r.rank r.inj live
  refine ⟨a, le_trans ?_ ha⟩
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (prod_le_prod (fun y hy => (hit x hx y hy).1) (fun y hy => (hit x hx y hy).2))
    (prod_nonneg fun t _ => h.κ0 t _)

theorem paid {H : ρ → ℚ} {P : ι → ℚ}
    (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (g : D.Geometry b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y)
    {cap : ℚ} (budget : M.total I b ≤ cap) :
    D.mass p ≤ cap := by
  obtain ⟨a,ha⟩ := D.toAssignment fallback h b0 g p hit
  exact ha.trans ((a.compare (Fintype.card_pos_iff.mpr ⟨fallback⟩) h).trans budget)

#print axioms liveRate
#print axioms toAssignment
#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
