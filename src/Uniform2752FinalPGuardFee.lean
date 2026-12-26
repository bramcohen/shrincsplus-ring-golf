import Uniform2752FinalPModelTerm

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the closed-form reduction of the guard table `hG` of
`cstPhys_term` (Uniform2752FinalPModelTerm), general in `k : Fin 3` and `q : ℕ`.
Statement first:
* `guard_fee_le`: for `D : GuardData μ p`, a word `v` and a threshold `θ ≥ 0`,
  `μ.ev (fun i => Moment.fee θ (D.g v i)) ≤ if θ = 0 then D.m v else D.second v / (4 * θ)`
  (`Moment.optimalAt` at `y = x`, `fee θ x ≤ x^2 / (4 θ)`, and `fee 0 x = x` for `x ≥ 0`,
  with `Law.affine`, `D.firstBound`, `D.secondBound`).
* `laneTheta_nonneg`.
* `hG_of_moments`: `hG` of `cstPhys_term` follows from the two moment tables: `h1` (the first
  moment `(guardData (routeOf k ∘ a)).m (coreWord k z)` times `2^40 * rho^(slack q s + s.h)` is at
  most `G s r` when `laneTheta q s.k r = 0`) and `h2` (the second moment divided by
  `4 * laneTheta q s.k r`, same factor, is at most `G s r` otherwise).
The hypotheses are jointly satisfiable: take `G` large; `h1` and `h2` are finite suprema over
the tuples `a` and cores `z`. What remains is the numeric bound on `momentAt` in terms of `s.k`. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem guard_fee_le {I H : Type} [Fintype I] [Fintype H] {μ : Short2755.Primary.RateAudit.Law I}
    {p : Tapes H} (D : GuardData μ p) (v : Word44) (θ : ℚ) (hθ : 0 ≤ θ) :
    μ.ev (fun i => Moment.fee θ (D.g v i)) ≤
      if θ = 0 then D.m v else D.second v / (4 * θ) := by
  by_cases h0 : θ = 0
  · rw [if_pos h0]
    subst h0
    have h1 : μ.ev (fun i => Moment.fee 0 (D.g v i)) ≤ 0 + 1 * μ.ev (D.g v) := by
      refine Short2755.Primary.RateAudit.Law.affine μ _ _ 0 1 fun i => ?_
      have hg := D.obs v i
      unfold Moment.fee Moment.cut
      rw [mul_zero, min_eq_right hg]
      simp
    exact h1.trans (by simpa using D.firstBound v)
  · rw [if_neg h0]
    have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
    have h1 : μ.ev (fun i => Moment.fee θ (D.g v i)) ≤
        0 + 1 / (4 * θ) * μ.ev (fun i => (D.g v i) ^ 2) := by
      refine Short2755.Primary.RateAudit.Law.affine μ _ _ 0 (1 / (4 * θ)) fun i => ?_
      calc Moment.fee θ (D.g v i) ≤ D.g v i - D.g v i + (D.g v i) ^ 2 / (4 * θ) :=
            Moment.optimalAt hpos le_rfl
        _ = 0 + 1 / (4 * θ) * (D.g v i) ^ 2 := by ring
    calc μ.ev (fun i => Moment.fee θ (D.g v i)) ≤ 0 + 1 / (4 * θ) * μ.ev (fun i => (D.g v i) ^ 2) :=
          h1
      _ ≤ 0 + 1 / (4 * θ) * D.second v :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.secondBound v) (by positivity))
      _ = D.second v / (4 * θ) := by ring

theorem laneTheta_nonneg (q K r : ℕ) : 0 ≤ laneTheta q K r := by
  unfold laneTheta
  split_ifs
  · exact le_rfl
  · have hU : (0 : ℚ) ≤ Load.unitCap 0 := Load.capPos 0
    have hW : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hW hU) (by norm_num))
        (by positivity)) (by positivity)) (by positivity))
      (by positivity)

theorem hG_of_moments (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (h1 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → laneTheta q s.k r = 0 →
      ∀ (a : Fin q → Reentry.Core k) (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (Reentry.guardData (Reentry.routeOf k ∘ a)).m (Reentry.coreWord k z) ≤ G s r)
    (h2 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → laneTheta q s.k r ≠ 0 →
      ∀ (a : Fin q → Reentry.Core k) (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        ((Reentry.guardData (Reentry.routeOf k ∘ a)).second (Reentry.coreWord k z) /
          (4 * laneTheta q s.k r)) ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → ∀ (a : Fin q → Reentry.Core k)
      (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (Reentry.guardLaw (Fin q)).ev (fun c => Moment.fee (laneTheta q s.k r)
          ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) c)) ≤ G s r := by
  intro s hs r hr a z
  have hrho : (0 : ℚ) < rho := by unfold rho; norm_num
  have hC : (0 : ℚ) ≤ (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) :=
    (mul_pos (pow_pos two_pos _) (pow_pos hrho _)).le
  have hg := guard_fee_le (Reentry.guardData (Reentry.routeOf k ∘ a)) (Reentry.coreWord k z)
    (laneTheta q s.k r) (laneTheta_nonneg q s.k r)
  by_cases h0 : laneTheta q s.k r = 0
  · rw [if_pos h0] at hg
    exact (mul_le_mul_of_nonneg_left hg hC).trans (h1 s hs r hr h0 a z)
  · rw [if_neg h0] at hg
    exact (mul_le_mul_of_nonneg_left hg hC).trans (h2 s hs r hr h0 a z)

#print axioms guard_fee_le
#print axioms hG_of_moments
end
end Uniform2754.ChainDetailed.Product
