import Uniform2752GuardFeeFlat
import Uniform2752FinalPGuardFeeConv

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

section
variable {H : Type} [Fintype H] [DecidableEq H]

theorem average_draws_eq (c : Site) (w : H → Site → ℚ) (φ : ℚ → ℚ) :
    Masks.average (draws w) decode (fun g => φ (Masks.pass PhysicalRanks.uniform (realize c) g)) =
      ∑ e : H → Site, (∏ j, w j (e j)) *
        (guardLaw H).ev (fun col => φ (PhysicalRanks.fraction c (couple (e, col)))) := by
  rw [Masks.average, ← couple.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [guardMean, avg, Fintype.card_fun, Nat.cast_pow, sum_div, mul_sum]
  apply sum_congr rfl
  intro col _
  change (∏ j, w j (e j) / (Fintype.card Column : ℚ)) *
    φ (PhysicalRanks.fraction c (couple (e, col))) = _
  rw [prod_div_distrib, prod_const, card_univ]
  ring

theorem average_fee_eq (c : Site) (w : H → Site → ℚ) (θ : ℚ) :
    Masks.average (draws w) decode (fun g => Moment.fee θ (Masks.pass PhysicalRanks.uniform (realize c) g)) =
      ∑ e : H → Site, (∏ j, w j (e j)) * guardFeeFn θ c e :=
  average_draws_eq c w (Moment.fee θ)
end

section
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
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry
