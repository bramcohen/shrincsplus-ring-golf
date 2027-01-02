import SignLogCapMomentHTCouple2752
import Uniform2754CallsScan

/-! The purely combinatorial old-square supplier for a valid HT shape.
See docs/reduction/SharedCutoffCriterion2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolfCandidate.Match (disc)
open Uniform2752.Trees (Shape)
open Uniform2752.Salt (Tape reach)
open scoped Classical
set_option autoImplicit false

/-- Every join has enough discoveries in its full old child square to fill
its old output capacity. -/
def OldSquareGood : (sh : Shape) → ResTree sh → Prop
  | .leaf _, _ => True
  | .join _ C N a b, (rho, L, R) =>
      N ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left rho)
        (Uniform2752.Salt.right rho) (2 * C)).length ∧
      OldSquareGood a L ∧ OldSquareGood b R

/-- Every join supplies its assigned demand, recursively through the
alternating stopping clock. -/
def IdealSupply : (sh : Shape) → ResTree sh → ℕ → Prop
  | .leaf _, _, _ => True
  | .join _ C _ a b, (rho, L, R), T =>
      T ≤ (disc Uniform2752.Salt.same (Uniform2752.Salt.left rho)
        (Uniform2752.Salt.right rho) (2 * C)).length ∧
      IdealSupply a L ((reach rho T + 1) / 2) ∧
      IdealSupply b R (reach rho T / 2)

private theorem reach_le_twice {R : Type} [Fintype R] [DecidableEq R]
    [Nonempty R] {C : ℕ} (rho : Tape C R) (T : ℕ) :
    reach rho T ≤ 2 * C := by
  unfold reach
  have h := Uniform2754.Calls.stop_bound (Uniform2752.Salt.same (R := R))
    (Uniform2752.Salt.left rho) (Uniform2752.Salt.right rho) T
  have hl : (Uniform2752.Salt.left rho).length = C := by
    simp [Uniform2752.Salt.left]
  have hr : (Uniform2752.Salt.right rho).length = C := by
    simp [Uniform2752.Salt.right]
  omega

/-- Full old-square supply implies supply at every recursively assigned
demand no larger than the shape's output capacity. -/
theorem idealSupply_of_oldSquareGood :
    ∀ {sh : Shape} (valid : sh.valid = true) (rho : ResTree sh),
      OldSquareGood sh rho → ∀ {T : ℕ}, T ≤ sh.out → IdealSupply sh rho T := by
  intro sh
  induction sh with
  | leaf n =>
      intro valid rho good T small
      trivial
  | join m C N a b ihA ihB =>
      intro valid rho good T small
      rcases rho with ⟨rho, L, R⟩
      change T ≤ N at small
      change N ≤ _ ∧ OldSquareGood a L ∧ OldSquareGood b R at good
      rcases good with ⟨here, goodL, goodR⟩
      simp only [Shape.valid, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq] at valid
      obtain ⟨⟨⟨⟨⟨⟨_, ha_out⟩, hb_out⟩, _⟩, _⟩, va⟩, vb⟩ := valid
      have hreach : reach rho T ≤ 2 * C := reach_le_twice rho T
      have hsL : (reach rho T + 1) / 2 ≤ a.out := by omega
      have hsR : reach rho T / 2 ≤ b.out := by omega
      change T ≤ _ ∧ IdealSupply a L ((reach rho T + 1) / 2) ∧
        IdealSupply b R (reach rho T / 2)
      exact ⟨small.trans here, ihA va L goodL hsL, ihB vb R goodR hsR⟩

#print axioms idealSupply_of_oldSquareGood
end Alias29.U2752.LogCap.Price
