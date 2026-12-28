import Uniform2752InteriorFoldTicks

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md): `joint_of_schedules`, the
`joint` input of `hM1_of_fold` (`totalCost exactRows ≤ 4271/2`) with every arithmetic premise
discharged. The spill ceilings (`spill_ceil`), the 21,114 per-case tick checks (`caseT`) and the tick
sum `2,239,197,523 ≤ 2,239,234,048` (`case_total`) are proved. What remains are the physical
premises: the event `A` with its helper sets, marginals and cover (§2, the form of
`security_inputs`), nonnegative case schedules dominating `D ∧ A` (§3), and for each case the
average of its schedule at most `caseX / (u^q · 2^200)` (§§4–5; `caseX` is the generated numerator
of the case). Jointly satisfiable: `A` always false and all schedules zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

theorem joint_of_schedules (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (B₁ B₂ : (k : Fin 3) → (n : ℕ) → Ticket → Fin n → Finset Ticket)
    (B₃ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 10 → Fin n → Finset Ticket)
    (B₄ : (k : Fin 3) → (n : ℕ) → Ticket → Fin 11 → Fin n → Finset Ticket)
    (h₁ : ∀ k n r l, ((B₁ k n r l).card : ℚ) ≤ Fintype.card Ticket * (1 / ((16 * 2^k.val : ℕ) : ℚ)))
    (h₂ : ∀ k n r l, ((B₂ k n r l).card : ℚ) ≤
      Fintype.card Ticket * (1 / (16 * ((16 * 2^k.val : ℕ) : ℚ))))
    (h₃ : ∀ k n r b l, ((B₃ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (h₄ : ∀ k n r b l, ((B₄ k n r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ k n a r, ¬ A k n a r →
      34 ≤ (_root_.Uniform2752.Spill.hits (B₁ k n r) a).card ∨
      19 ≤ (_root_.Uniform2752.Spill.hits (B₂ k n r) a).card ∨
      (∃ b, 13 ≤ (_root_.Uniform2752.Spill.hits (B₃ k n r b) a).card) ∨
      ∃ b, 15 ≤ (_root_.Uniform2752.Spill.hits (B₄ k n r b) a).card)
    (sched : (k : Fin 3) → (n : ℕ) → Bool × ℕ × ℕ → Bucket n → Ticket → ℚ)
    (pos : ∀ k n, ∀ c ∈ cases k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases k (i.val+1), sched k (i.val+1) c a r)
    (hX : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (fun r : Ticket => sched k (i.val+1) c a r)) ≤
        caseX k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 :=
  joint_of_cases A B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ cover sched pos dom caseX caseTicks hX
    (fun k i hq c hc => caseT k i hq c hc) case_total

#print axioms joint_of_schedules

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
