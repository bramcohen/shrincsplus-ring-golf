import Uniform2752LargeSweepProfile

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

theorem profile_cap {X : Type} {q : ℕ} (k : Fin 3) (w : Fin 11 → Words X)
    (g : Fin 30 → ℚ) (h : History) (E : Bucket q → Ticket → Prop)
    (retained : ∀ a r, E a r → MiddleBand.sweepAllowed (MiddleBand.physical k q) a r)
    (cap : ∀ y, validProfile k h y →
      prob q (fun a r => (E a r ∧ encode k a r = h) ∧ arrivalCode k a r = y) ≤
        startMass k q h.1 * (g (h.2 10).1 *
          ∏ b, (w b).entry (previousCount h b) (h.2 b).1 (y b))) :
    prob q (fun a r => E a r ∧ encode k a r = h) ≤
      startMass k q h.1 * productMass g (fun b => (w b).block k b) h.1 h.2 := by
  rw [fiber_sum (fun a r => arrivalCode k a r)]
  have total := sum_fixed g (fun b => (w b).refineBlock k b) h.1 h.2
  refine le_trans ?_ (le_of_eq (congrArg (startMass k q h.1 * ·) total))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : validProfile k h y
  · rw [word_product k w g h y hy]
    exact cap y hy
  · rw [invalid_zero k w g h y hy]
    have empty : ∀ a r, ¬ ((E a r ∧ encode k a r = h) ∧ arrivalCode k a r = y) := by
      rintro a r ⟨⟨ha,rfl⟩,rfl⟩
      exact hy (fun b => encoded_step k a r (retained a r ha) b)
    simp [prob,avg,Masks.ind,empty]

#print axioms profile_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
