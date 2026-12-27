import Uniform2752FinalPGuardFeeConv
import Uniform2752QuietAvgEq
import Uniform2752QuietGuardEquiv

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the product fill average of the guard fee against `feeConvRun`.
Statement first. `bridge_run`: for slots `h : H` with rates `a h`, `pp h` and side probabilities `P h` such that each slot is either a center
(`a h = 1`, `pp h = 0`) or a side (`a h = 0`, `pp h = P h / 6`, `0 ≤ P h ≤ 1`), and `0 ≤ θ`,
`∑ e : H → Site, (∏ h, fill c (a h) (pp h) (e h)) * guardFeeFn θ c e ≤
  Saturate.run (fun t => cellGuardFee (card {h // a h = 1}) t θ) ((univ : Finset {h // ¬ a h = 1}).toList.map fun s => P s.1) 0`.
The proof reindexes the slots by `{h // a h = 1} ⊕ {h // ¬ a h = 1}` (`Equiv.sumCompl`) with `guardFee_equiv` and `average_fee_eq`, and applies `feeConvRun`.
The hypotheses are jointly satisfiable (for example `H` empty, or all slots centers). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

theorem bridge_run {H : Type} [Fintype H] [DecidableEq H] (c : Site) (a pp P : H → ℚ) {θ : ℚ}
    (hθ : 0 ≤ θ)
    (hsl : ∀ h, (a h = 1 ∧ pp h = 0) ∨ (a h = 0 ∧ pp h = P h / 6 ∧ 0 ≤ P h ∧ P h ≤ 1)) :
    ∑ e : H → Site, (∏ h, fill c (a h) (pp h) (e h)) * guardFeeFn θ c e ≤
      Saturate.run (fun t => cellGuardFee (Fintype.card {h // a h = 1}) t θ)
        (((univ : Finset {h // ¬ a h = 1}).toList).map fun s => P s.1) 0 := by
  let ψ : {h // a h = 1} ⊕ {h // ¬ a h = 1} ≃ H := Equiv.sumCompl (fun h => a h = 1)
  have hw : ∀ j, fill c (PhysicalRanks.centered {h // a h = 1} {h // ¬ a h = 1} j)
      (PhysicalRanks.edge {h // a h = 1} (fun s : {h // ¬ a h = 1} => P s.1) j) =
      fill c (a (ψ j)) (pp (ψ j)) := by
    rintro (k | s)
    · have h1 : a k.1 = 1 := k.2
      have h2 : pp k.1 = 0 := by
        rcases hsl k.1 with h | h
        · exact h.2
        · rw [h.1] at h1
          norm_num at h1
      simp [PhysicalRanks.centered, PhysicalRanks.edge, ψ, h1, h2]
    · have h1 : ¬ a s.1 = 1 := s.2
      rcases hsl s.1 with h | h
      · exact (h1 h.1).elim
      · simp [PhysicalRanks.centered, PhysicalRanks.edge, ψ, h.1, h.2.1]
  have hp : ∀ s : {h // ¬ a h = 1}, 0 ≤ P s.1 ∧ P s.1 ≤ 1 := by
    intro s
    rcases hsl s.1 with h | h
    · exact (s.2 h.1).elim
    · exact h.2.2
  let E : (H → Site) ≃ ({h // a h = 1} ⊕ {h // ¬ a h = 1} → Site) :=
    Equiv.arrowCongr ψ.symm (Equiv.refl Site)
  have hE : ∀ e, E e = fun j => e (ψ j) := fun e => by
    funext j
    simp [E, Equiv.arrowCongr_apply]
  have key : ∑ e : H → Site, (∏ h, fill c (a h) (pp h) (e h)) * guardFeeFn θ c e =
      Masks.average
        (draws (fun j => fill c (PhysicalRanks.centered {h // a h = 1} {h // ¬ a h = 1} j)
          (PhysicalRanks.edge {h // a h = 1} (fun s : {h // ¬ a h = 1} => P s.1) j))) decode
        (fun g => Moment.fee θ (Masks.pass PhysicalRanks.uniform (realize c) g)) := by
    rw [average_fee_eq]
    rw [← Equiv.sum_comp E (fun e' => (∏ j, fill c (PhysicalRanks.centered {h // a h = 1} {h // ¬ a h = 1} j)
          (PhysicalRanks.edge {h // a h = 1} (fun s : {h // ¬ a h = 1} => P s.1) j) (e' j)) *
        guardFeeFn θ c e')]
    refine sum_congr rfl fun e _ => ?_
    rw [hE]
    congr 1
    · calc (∏ h, fill c (a h) (pp h) (e h))
          = ∏ j, fill c (a (ψ j)) (pp (ψ j)) (e (ψ j)) :=
            (Equiv.prod_comp ψ (fun h => fill c (a h) (pp h) (e h))).symm
        _ = _ := prod_congr rfl fun j _ => by rw [hw j]
    · exact (guardFee_equiv θ c ψ e).symm
  rw [key]
  exact feeConvRun c (fun s : {h // ¬ a h = 1} => P s.1) hp hθ

#print axioms bridge_run
end
end Short2755.Primary.RootGame.Alias29.Reentry
