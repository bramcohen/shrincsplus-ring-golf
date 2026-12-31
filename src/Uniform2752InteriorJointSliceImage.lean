import Uniform2752InteriorJointRecordImage
import Uniform2752InteriorJointRecordKey
import Uniform2752InteriorParamAmount

/-! JointSliceImage2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
  (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
  (t : Columns (finalState u).2.2.1.val z.2)
local notation "S" => fromTickets k q lo hi menu
local notation "Idx" => (RosterFor q u z.2 × TermIndex q)
open RootElim

theorem meanPaid {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    [Fintype Ω] [Fintype Λ] {M : Model ι ρ} {I : Finset ρ} {H : ρ → ℚ} {P b : ι → ℚ}
    (D : M.Histories I Ω Λ) (fallback : Λ) (p : Ω → ι → ℚ)
    (A : Ω → ℚ) (common cap : ℚ) (nn : 0 ≤ common)
    (off : ∀ x ∉ D.W, A x = 0)
    (price : ∀ x ∈ D.W, A x ≤ common *
      ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y))
    (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y) (geom : D.Geometry b)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y)
    (budget : M.total I b ≤ cap) :
    ∑ x, A x ≤ common * cap := by
  calc
    _ = ∑ x ∈ D.W, A x := (sum_subset (subset_univ _) (fun x _ => off x)).symm
    _ ≤ common * D.mass p := by
      rw [RootElim.Model.Histories.mass,mul_sum]
      exact sum_le_sum price
    _ ≤ _ := mul_le_mul_of_nonneg_left (D.paid fallback h b0 geom p hit budget) nn

theorem sliceImage {B : Type} [Fintype B] {Ω : B → Type} [∀ v, Fintype (Ω v)]
    (enc : Bucket q → Ticket → Idx → Σ v, Ω v)
    (cost : B → ℚ)
    (pay : ∀ v, (∑ x : Ω v, startMean k z.1
      (groupDraw enc (termPiece k lo hi menu c u z t) ⟨v,x⟩)) ≤ cost v) :
    (∑ f, startMean k z.1 (forcedDraw S c u z t f)) ≤ ∑ v, cost v := by
  rw [recordImage k lo hi menu c u z t enc,Fintype.sum_sigma]
  exact sum_le_sum fun v _ => pay v

#print axioms meanPaid
#print axioms sliceImage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
