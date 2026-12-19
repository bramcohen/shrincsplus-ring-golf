import Uniform2754HighSourceOrderedEventOrdRunGasKap
import Uniform2754HighSourceOrderedEventOrdRunGas3
import Uniform2754HighSourceOrderedEventOrdRunMerge
import Uniform2754HighSourceOrderedEventOrdListSlack
/-!
Bridge from the rational run-gas certificate (`OrdRunGasKap`, `OrdRunGas3`) to real run/list potentials
(`OrdRunPot`, `OrdRunMerge`, `OrdListSlack`).  No `sorry`, no `native_decide`.  Additive, new names;
independent of the Site chain.

`prefac`                      : optimal block prefactor `kap (s+1) * (kap s - kap (s+1)) / (kap s - 1)`.
`prefac_hyps`                 : algebraic verification of `Zrun_block_le`'s two prefactor hypotheses for `s = 10..40`.
`Zrun_block_le_kap`           : `OrdRunGas3.Zrun_block_le` instantiated with `RunGasKap` for every `s = 10..40`.
`Zrun_cast_mul_Lam_le_runPot` : `LamR * (Zrun ... : ℝ) ≤ runPot LamR (kapR s) (l.count true)`.
`listPot_kapR_step_le`        : `listPot LamR (kapR (s + 1)) l ≤ listPot LamR (kapR s) l`.
`listPot_kapR_step_slack`     : exact per-site contraction factor `(kapR (s + 1) / kapR s) ^ l.sum`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace RunGasPot
noncomputable section

/-- Optimal block prefactor `A_s = kap (s+1) * (kap s - kap (s+1)) / (kap s - 1)` for `Zrun_block_le`. -/
def prefac (s : ℕ) : ℚ :=
  RunGasKap.kap (s + 1) * (RunGasKap.kap s - RunGasKap.kap (s + 1)) / (RunGasKap.kap s - 1)

/-- Real-valued certificate activity `kap_s`. -/
def kapR (s : ℕ) : ℝ := (RunGasKap.kap s : ℝ)

/-- Real-valued per-run potential `Lam = 5`. -/
def LamR : ℝ := (RunGasKap.Lam : ℝ)

theorem one_le_kap (s : ℕ) (h10 : 10 ≤ s) (h41 : s ≤ 41) : 1 ≤ RunGasKap.kap s := by
  rcases eq_or_lt_of_le h41 with rfl | hlt
  · rw [RunGasKap.kap_41]
  · exact (RunGasKap.kap_step s h10 (Nat.lt_succ_iff.mp hlt)).2.2.2

theorem one_lt_kap (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) : 1 < RunGasKap.kap s := by
  have hlt := (RunGasKap.kap_step s h10 h40).2.2.1
  have h1 := one_le_kap (s + 1) (by omega) (by omega)
  linarith

theorem prefac_hyps (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) :
    RunGasKap.kap s - RunGasKap.kap (s + 1) ≤ prefac s ∧
      RunGasKap.kap (s + 1) * (RunGasKap.kap s - RunGasKap.kap (s + 1)) ≤
        prefac s * (RunGasKap.kap s - 1) := by
  obtain ⟨_, hstep, hlt, _⟩ := RunGasKap.kap_step s h10 h40
  have h1lt : 1 < RunGasKap.kap s := one_lt_kap s h10 h40
  have hd : 0 < RunGasKap.kap s - 1 := by linarith
  have hdiff : 0 < RunGasKap.kap s - RunGasKap.kap (s + 1) := by linarith
  have hK : RunGasKap.kap s - 1 ≤ RunGasKap.kap (s + 1) := by linarith
  have hmul : prefac s * (RunGasKap.kap s - 1) =
      RunGasKap.kap (s + 1) * (RunGasKap.kap s - RunGasKap.kap (s + 1)) := by
    unfold prefac
    field_simp [ne_of_gt hd]
  constructor
  · nlinarith
  · exact le_of_eq hmul.symm

/-- `OrdRunGas3.Zrun_block_le` instantiated with the `RunGasKap` certificate at any date `s = 10..40`. -/
theorem Zrun_block_le_kap (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w)
    (hw : w ≤ RunGasKap.wbar) (c : ℕ) :
    Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false ≤
        1 + prefac s * (RunGasKap.kap s ^ c - 1) ∧
      (RunGasKap.kap s - RunGasKap.kap (s + 1)) *
          (Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) true - 1) ≤
        prefac s * (RunGasKap.kap s ^ c - 1) := by
  obtain ⟨hu, hk, hkl, _, _, hroot⟩ := RunGasKap.kap_zrun_hyps s h10 h40 hw0 hw
  have h1lt := one_lt_kap s h10 h40
  obtain ⟨hA1, hA2⟩ := prefac_hyps s h10 h40
  exact Zrun_block_le hu hk hkl h1lt hroot hA1 hA2 c

theorem kapR_nonneg (s : ℕ) : 0 ≤ kapR s := by
  unfold kapR
  exact_mod_cast RunGasKap.kap_nonneg s

theorem kapR_step_le (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) : kapR (s + 1) ≤ kapR s := by
  unfold kapR
  exact_mod_cast (RunGasKap.kap_step s h10 h40).2.2.1.le

theorem one_le_LamR : 1 ≤ LamR := by
  unfold LamR RunGasKap.Lam
  norm_num

theorem Zrun_cast_mul_Lam_le_runPot (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w)
    (hw : w ≤ RunGasKap.wbar) (l : List Bool) :
    LamR * ((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) l false : ℚ) : ℝ) ≤
      runPot LamR (kapR s) (l.count true) := by
  have hz : ((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) l false : ℚ) : ℝ) ≤
      kapR s ^ l.count true := by
    unfold kapR
    exact_mod_cast (RunGasKap.Zrun_le_kap s h10 h40 hw0 hw l).1
  unfold runPot
  exact mul_le_mul_of_nonneg_left hz (zero_le_one.trans one_le_LamR)

theorem listPot_kapR_step_le (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) (l : List ℕ) :
    listPot LamR (kapR (s + 1)) l ≤ listPot LamR (kapR s) l :=
  listPot_mono_kap (zero_le_one.trans one_le_LamR) (kapR_nonneg (s + 1)) (kapR_step_le s h10 h40) l

theorem listPot_kapR_step_slack (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) (l : List ℕ) :
    listPot LamR (kapR (s + 1)) l ≤ (kapR (s + 1) / kapR s) ^ l.sum * listPot LamR (kapR s) l := by
  have hkpos : 0 < kapR s := by
    unfold kapR
    have h1 := one_lt_kap s h10 h40
    have h1R : (1 : ℝ) < (RunGasKap.kap s : ℝ) := by exact_mod_cast h1
    linarith
  have heq : kapR (s + 1) ≤ (kapR (s + 1) / kapR s) * kapR s := by
    rw [div_mul_cancel₀ _ (ne_of_gt hkpos)]
  exact listPot_le_of_slack (zero_le_one.trans one_le_LamR) hkpos.le (kapR_nonneg (s + 1)) heq l

#print axioms prefac_hyps
#print axioms Zrun_block_le_kap
#print axioms Zrun_cast_mul_Lam_le_runPot
#print axioms listPot_kapR_step_le
#print axioms listPot_kapR_step_slack
end
end RunGasPot
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
