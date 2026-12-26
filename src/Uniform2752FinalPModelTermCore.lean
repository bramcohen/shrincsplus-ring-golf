import Uniform2752FinalPModelTerm
import Uniform2752FinalPHistoryCard
import Uniform2752FinalPGuardFee

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPModelTerm` (`cstPhys_term`, same proof); changes: the hypothesis
`hcard` (false for an arbitrary walk `w`, as found by an independent reader) is removed; the
proof uses `historyCard` (Uniform2752FinalPHistoryCard) at the walk `fromRoute (coreWord k w.1)`
of the witness core, which is the only place `hcard` was used. The landed `cstPhys_term` and
`hG_of_moments` are not edited.
Statement first:
* `cstPhys_term'`: for `s` with `Supported q 11 s` and `r <= 48`, `CstPhys k q 11 s r <= G s r`,
  from `hG0` (`G` nonnegative there, status (a)) and `hG` (the guard table, status (c)).
* `cstPhys_term_moments`: the same conclusion from the two moment tables `h1`, `h2` of
  `hG_of_moments` (Uniform2752FinalPGuardFee), without any further hypothesis.
The hypotheses are jointly satisfiable: take `G` large (the right side of `hG` is a finite
supremum over the tuples `a` and the cores `z`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact Paired.ChainHistory
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem cstPhys_term' (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (hG : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → ∀ (a : Fin q → Reentry.Core k)
      (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (Reentry.guardLaw (Fin q)).ev (fun c => Moment.fee (laneTheta q s.k r)
          ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) c)) ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhys k q 11 s r ≤ G s r := by
  intro s hs r hr
  have hCst : CstPhys k q 11 s r = rawCstPhys k q 11 s r := by
    unfold CstPhys
    dsimp only
    split_ifs with h
    · exact absurd h.2.1 (by norm_num)
    · rfl
  rw [hCst]
  unfold rawCstPhys
  rw [if_pos ⟨le_rfl, hr⟩]
  dsimp only
  have hexp : 40 + 12 * (11 - 11) = 40 := rfl
  rw [hexp]
  have hrho : (0 : ℚ) < rho := by unfold rho; norm_num
  have hC : (0 : ℚ) < (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) :=
    mul_pos (pow_pos two_pos _) (pow_pos hrho _)
  have hGC : 0 ≤ G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h)) :=
    div_nonneg (hG0 s hs r hr) hC.le
  obtain ⟨Gnn, hGnn⟩ : ∃ g : ℚ≥0, (g : ℚ) = G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h)) :=
    ⟨⟨_, hGC⟩, rfl⟩
  have hsup : ∀ w ∈ univ.filter (validWitness k q 11 s),
      (∑ a ∈ Fintype.piFinset w.2.2, suffixScoreAt k a (Reentry.coreWord k w.1) 11 r) /
        (∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus) ≤ Gnn := by
    intro w hw
    have hv : validWitness k q 11 s w := (mem_filter.mp hw).2
    have hv' := hv
    simp only [validWitness] at hv'
    obtain ⟨_, hne, hH⟩ := hv'
    have hcardw : ∀ h, ((w.2.2 h).card : ℚ≥0) ≤ minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus :=
      fun h => historyCard k w.1 _ _ (hH h)
    have hpos : ∀ h, (0 : ℚ≥0) < ((w.2.2 h).card : ℚ≥0) :=
      fun h => Nat.cast_pos.mpr (card_pos.mpr (hne h))
    have hden : 0 < ∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus :=
      Finset.prod_pos fun h _ => lt_of_lt_of_le (hpos h) (hcardw h)
    have hscore : ∀ a ∈ Fintype.piFinset w.2.2,
        suffixScoreAt k a (Reentry.coreWord k w.1) 11 r ≤ Gnn := by
      intro a ha
      have ha' := Fintype.mem_piFinset.mp ha
      refine NNRat.coe_le_coe.mp ?_
      rw [suffixScoreAt_eleven_coe k a _ r hr, kEnd_eq_k k q s w hv a ha', hGnn]
      refine max_le hGC ?_
      rw [le_div_iff₀ hC]
      have h1 := hG s hs r hr a w.1
      calc _ = (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) * _ := mul_comm _ _
        _ ≤ G s r := h1
    refine (div_le_iff₀ hden).mpr ?_
    calc ∑ a ∈ Fintype.piFinset w.2.2, suffixScoreAt k a (Reentry.coreWord k w.1) 11 r
        ≤ ∑ a ∈ Fintype.piFinset w.2.2, Gnn := Finset.sum_le_sum hscore
      _ = ((Fintype.piFinset w.2.2).card : ℚ≥0) * Gnn := by rw [sum_const, nsmul_eq_mul]
      _ = (∏ h : Fin q, ((w.2.2 h).card : ℚ≥0)) * Gnn := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ (∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus) * Gnn :=
          mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod (fun _ _ => by positivity) fun h _ => hcardw h) (by positivity)
      _ = Gnn * ∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus := mul_comm _ _
  have hle := NNRat.coe_le_coe.mpr (Finset.sup_le hsup)
  rw [hGnn] at hle
  calc (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) * _
      ≤ (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h))) :=
        mul_le_mul_of_nonneg_left hle hC.le
    _ = G s r := by field_simp

theorem cstPhys_term_moments (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (h1 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → laneTheta q s.k r = 0 →
      ∀ (a : Fin q → Reentry.Core k) (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (Reentry.guardData (Reentry.routeOf k ∘ a)).m (Reentry.coreWord k z) ≤ G s r)
    (h2 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → laneTheta q s.k r ≠ 0 →
      ∀ (a : Fin q → Reentry.Core k) (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        ((Reentry.guardData (Reentry.routeOf k ∘ a)).second (Reentry.coreWord k z) /
          (4 * laneTheta q s.k r)) ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhys k q 11 s r ≤ G s r :=
  cstPhys_term' k q G hG0 (hG_of_moments k q G h1 h2)

#print axioms cstPhys_term'
#print axioms cstPhys_term_moments
end
end Uniform2754.ChainDetailed.Product
