import Uniform2752GuardFeeFlat
import Uniform2752QuietSym

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the guard fee is symmetric under permutations of the helper slots.
Statement first. `guard_perm`: `Guard (fun h => a (σ h)) b ↔ Guard a b` for a permutation `σ` (each flag is an `∃ h`, and the pair of
`X` flags an `∀ v, ∃ h`). `pass_perm`: `Masks.pass ρ target (fun h => a (σ h)) = Masks.pass ρ target a`.
`fraction_perm`: `fraction x (fun h => t (σ h)) = fraction x t` (the end of a helper does not depend on its index).
`guardFee_sym`: `SymFn (guardFeeFn θ c)`, by `fraction_perm` and the reindexing `col ↦ col ∘ σ⁻¹` of the average over columns.
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem guard_perm (σ : Equiv.Perm H) (a : H → End) (b : End) :
    Guard (fun h => a (σ h)) b ↔ Guard a b := by
  have key : ∀ P : End → Prop, (∃ h, P (a (σ h))) ↔ ∃ h, P (a h) := fun P =>
    ⟨fun ⟨h, hh⟩ => ⟨σ h, hh⟩, fun ⟨h, hh⟩ => ⟨σ.symm h, by simpa using hh⟩⟩
  unfold Guard
  exact and_congr (key (fun z => GuardS z b)) (and_congr (key (fun z => GuardT z b))
    (or_congr (key (fun z => GuardR z b)) (forall_congr' fun v => key (fun z => GuardX z b v))))

theorem pass_perm {T : Type} [Fintype T] (ρ : T → ℚ) (target : T → End) (σ : Equiv.Perm H)
    (a : H → End) :
    Contacts.Masks.pass ρ target (fun h => a (σ h)) = Contacts.Masks.pass ρ target a := by
  unfold Contacts.Masks.pass
  refine sum_congr rfl fun i _ => ?_
  simp only [guard_perm]

theorem fraction_perm (x : Site) (σ : Equiv.Perm H) (t : Sample H) :
    PhysicalRanks.fraction x (fun h => t (σ h)) = PhysicalRanks.fraction x t := by
  unfold PhysicalRanks.fraction
  exact pass_perm _ _ σ (fun h => decode h (t h))

theorem guardFee_sym (θ : ℚ) (c : Site) : SymFn (guardFeeFn (H := H) θ c) := by
  intro σ e
  unfold guardFeeFn
  rw [guardMean, guardMean]
  unfold avg
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Column)) _ _ fun col => ?_
  have h1 : couple (fun h => e (σ h), col) =
      fun h => (couple (e, Equiv.arrowCongr σ (Equiv.refl Column) col)) (σ h) := by
    funext h
    simp [couple, Equiv.arrowCongr_apply]
  rw [h1, fraction_perm]

#print axioms guard_perm
#print axioms guardFee_sym
end
end Short2755.Primary.RootGame.Alias29.Reentry
