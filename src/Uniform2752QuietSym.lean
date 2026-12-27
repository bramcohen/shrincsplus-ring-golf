import Uniform2752QuietType

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the offset average of a slot-symmetric function depends only on how many slots have each type.
Statement first. `SymFn F`: `F (fun h => e (σ h)) = F e` for every permutation `σ` of the slots and every site vector `e`.
`perm_of_fiber_card`: if two type vectors `τ τ' : H → Fin 3` have the same number of slots of each type there is a permutation `σ` with
`τ' (σ h) = τ h`. `avgOff_perm`: for `SymFn F` and `τ' (σ h) = τ h`, `avgOff c τ' F = avgOff c τ F`. `avgOff_counts`: for `SymFn F`, if
`τ`, `τ'` have the same fibre cards, `avgOff c τ F = avgOff c τ' F`.
The hypotheses are jointly satisfiable (for example `F` constant). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

def SymFn (F : (H → Site) → ℚ) : Prop :=
  ∀ (σ : Equiv.Perm H) (e : H → Site), F (fun h => e (σ h)) = F e

theorem perm_of_fiber_card (τ τ' : H → Fin 3)
    (hc : ∀ i : Fin 3, (univ.filter fun h => τ h = i).card = (univ.filter fun h => τ' h = i).card) :
    ∃ σ : Equiv.Perm H, ∀ h, τ' (σ h) = τ h := by
  have hf : ∀ i : Fin 3, {h // τ h = i} ≃ {h // τ' h = i} := fun i =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hc i)
  let σ : Equiv.Perm H :=
    (Equiv.sigmaFiberEquiv τ).symm.trans
      ((Equiv.sigmaCongrRight hf).trans (Equiv.sigmaFiberEquiv τ'))
  refine ⟨σ, fun h => ?_⟩
  simp only [σ, Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact (hf (τ h) ⟨h, rfl⟩).2

theorem avgOff_perm (c : Site) (F : (H → Site) → ℚ) (hF : SymFn F) (τ τ' : H → Fin 3)
    (σ : Equiv.Perm H) (hσ : ∀ h, τ' (σ h) = τ h) : avgOff c τ' F = avgOff c τ F := by
  unfold avgOff
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl shifts)) _ _ fun o => ?_
  have h1 : (fun h => pushι c (τ h, (Equiv.arrowCongr σ.symm (Equiv.refl shifts) o) h)) =
      fun h => (fun j => pushι c (τ' j, o j)) (σ h) := by
    funext h
    simp [Equiv.arrowCongr_apply, hσ h]
  rw [h1]
  exact (hF σ _).symm

theorem avgOff_counts (c : Site) (F : (H → Site) → ℚ) (hF : SymFn F) (τ τ' : H → Fin 3)
    (hc : ∀ i : Fin 3, (univ.filter fun h => τ h = i).card = (univ.filter fun h => τ' h = i).card) :
    avgOff c τ F = avgOff c τ' F := by
  obtain ⟨σ, hσ⟩ := perm_of_fiber_card τ τ' hc
  exact (avgOff_perm c F hF τ τ' σ hσ).symm

#print axioms perm_of_fiber_card
#print axioms avgOff_perm
#print axioms avgOff_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry
