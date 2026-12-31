import Uniform2752GuardFeeFlat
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
