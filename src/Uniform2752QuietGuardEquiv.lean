import Uniform2752GuardFeeFlat

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard fee does not depend on how the helper slots are indexed.
Statement first. For an equivalence `ψ : H' ≃ H` of helper index types:
`guard_equiv`: `Guard (fun j => a (ψ j)) b ↔ Guard a b` (each flag is an `∃ h`, and the `X` pair an `∀ v, ∃ h`);
`pass_equiv`: `Masks.pass ρ target (fun j => a (ψ j)) = Masks.pass ρ target a`;
`fraction_equiv`: `fraction x (fun j => t (ψ j)) = fraction x t` (the end of a helper does not depend on its index);
`guardFee_equiv`: `guardFeeFn θ c (fun j => e (ψ j)) = guardFeeFn θ c e`, by `fraction_equiv` and the reindexing
`col ↦ col ∘ ψ⁻¹` of the average over columns.
In particular the fee of the slots indexed by `Fin q` equals the fee indexed by the sum of the centered and the side slots.
The hypotheses are jointly satisfiable (for example `ψ = Equiv.refl _`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

theorem guard_equiv (ψ : H' ≃ H) (a : H → End) (b : End) :
    Guard (fun j => a (ψ j)) b ↔ Guard a b := by
  have key : ∀ P : End → Prop, (∃ j, P (a (ψ j))) ↔ ∃ h, P (a h) := fun P =>
    ⟨fun ⟨j, hj⟩ => ⟨ψ j, hj⟩, fun ⟨h, hh⟩ => ⟨ψ.symm h, by simpa using hh⟩⟩
  unfold Guard
  exact and_congr (key (fun z => GuardS z b)) (and_congr (key (fun z => GuardT z b))
    (or_congr (key (fun z => GuardR z b)) (forall_congr' fun v => key (fun z => GuardX z b v))))

theorem pass_equiv {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End) (ψ : H' ≃ H)
    (a : H → End) :
    Contacts.Masks.pass ρ target (fun j => a (ψ j)) = Contacts.Masks.pass ρ target a := by
  unfold Contacts.Masks.pass
  refine sum_congr rfl fun i _ => ?_
  simp only [guard_equiv]

theorem fraction_equiv (x : Site) (ψ : H' ≃ H) (t : Sample H) :
    PhysicalRanks.fraction x (fun j => t (ψ j)) = PhysicalRanks.fraction x t := by
  unfold PhysicalRanks.fraction
  exact pass_equiv _ _ ψ (fun h => decode h (t h))

theorem guardFee_equiv (θ : ℚ) (c : Site) (ψ : H' ≃ H) (e : H → Site) :
    guardFeeFn (H := H') θ c (fun j => e (ψ j)) = guardFeeFn (H := H) θ c e := by
  unfold guardFeeFn
  rw [guardMean, guardMean]
  unfold avg
  have hs : ∑ col : H' → Column,
      Moment.fee θ (PhysicalRanks.fraction c (couple (fun j => e (ψ j), col))) =
      ∑ col : H → Column, Moment.fee θ (PhysicalRanks.fraction c (couple (e, col))) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr ψ (Equiv.refl Column)) _ _ fun col => ?_
    have h1 : couple (fun j => e (ψ j), col) =
        fun j => (couple (e, Equiv.arrowCongr ψ (Equiv.refl Column) col)) (ψ j) := by
      funext j
      simp [couple, Equiv.arrowCongr_apply]
    rw [h1, fraction_equiv]
  rw [hs, Fintype.card_congr (Equiv.arrowCongr ψ (Equiv.refl Column))]

#print axioms guard_equiv
#print axioms guardFee_equiv
end
end Short2755.Primary.RootGame.Alias29.Reentry
