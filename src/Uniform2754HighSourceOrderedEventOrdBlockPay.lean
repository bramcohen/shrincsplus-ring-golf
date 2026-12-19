import Uniform2754HighSourceOrderedEventOrdRunGasPot
import Uniform2754HighSourceOrderedEventOrdSliceAlg
/-!
Paying an uncredited root-facing factor `Xi` on a block from the `OrdRunGas3` prefactor slack,
plus multi-block product bounds into `listPot`.  No `sorry`, no `native_decide`.  Additive, new names;
independent of the Site chain.

`block_pay_Xi`            : general payment inequality: if `Z ≤ 1 + A * (lam ^ c - 1)`, `0 ≤ Xi`,
                            `Xi * A ≤ 1`, and `1 ≤ lam`, then `1 + Xi * (Z - 1) ≤ lam ^ c`.
`Zrun_block_pay_Xi_kap`   : instantiates `block_pay_Xi` with `RunGasKap` and `RunGasPot.prefac s` for `s = 10..40`.
`Zrun_block_pay_Xi_real`  : real-valued form paying `Xi` into `runPot LamR (kapR s) c`.
`prefac_le_13_100`, `prefac_le_9_50`, `prefac_le_2_5`, `prefac_le_one` : certified date-band bounds on `prefac s`.
`listProd_le_listPot`     : product of per-block weights bounded by `runPot` is bounded by `listPot`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace BlockPay
noncomputable section

/-- Paying an uncredited factor `Xi` on the nonempty configurations of a block when `Xi * A ≤ 1`. -/
theorem block_pay_Xi {Z A lam Xi : ℚ} (hZ : Z ≤ 1 + A * (lam ^ c - 1))
    (hXi : 0 ≤ Xi) (hpay : Xi * A ≤ 1) (hlam : 1 ≤ lam) :
    1 + Xi * (Z - 1) ≤ lam ^ c := by
  have hpow : 0 ≤ lam ^ c - 1 := by
    have := one_le_pow₀ (n := c) hlam
    linarith
  have h1 : Xi * (Z - 1) ≤ Xi * (A * (lam ^ c - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hXi
  have h2 : (Xi * A) * (lam ^ c - 1) ≤ 1 * (lam ^ c - 1) :=
    mul_le_mul_of_nonneg_right hpay hpow
  nlinarith

/-- Root-facing block payment for `RunGasKap` at date `s = 10..40` whenever `Xi * prefac s ≤ 1`. -/
theorem Zrun_block_pay_Xi_kap (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi : 0 ≤ Xi) (hpay : Xi * RunGasPot.prefac s ≤ 1)
    (c : ℕ) :
    1 + Xi * (Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false - 1) ≤
      RunGasKap.kap s ^ c := by
  have hZ := (RunGasPot.Zrun_block_le_kap s h10 h40 hw0 hw c).1
  have hlam := RunGasPot.one_le_kap s h10 (by omega)
  exact block_pay_Xi hZ hXi hpay hlam

/-- Real-valued version of `Zrun_block_pay_Xi_kap` scaled by `LamR` into `runPot`. -/
theorem Zrun_block_pay_Xi_real (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi : 0 ≤ Xi) (hpay : Xi * RunGasPot.prefac s ≤ 1)
    (c : ℕ) :
    RunGasPot.LamR *
        (1 + (Xi : ℝ) * (((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) - 1)) ≤
      runPot RunGasPot.LamR (RunGasPot.kapR s) c := by
  have hQ := Zrun_block_pay_Xi_kap s h10 h40 hw0 hw hXi hpay c
  have hR : 1 + (Xi : ℝ) *
      (((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) - 1) ≤
      RunGasPot.kapR s ^ c := by
    unfold RunGasPot.kapR
    exact_mod_cast hQ
  unfold runPot
  exact mul_le_mul_of_nonneg_left hR (zero_le_one.trans RunGasPot.one_le_LamR)

theorem prefac_pos (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) : 0 < RunGasPot.prefac s := by
  have hdiff : 0 < RunGasKap.kap s - RunGasKap.kap (s + 1) := by
    linarith [(RunGasKap.kap_step s h10 h40).2.2.1]
  have hle := (RunGasPot.prefac_hyps s h10 h40).1
  linarith

theorem prefac_le_13_100 (s : ℕ) (h10 : 10 ≤ s) (h15 : s ≤ 15) :
    RunGasPot.prefac s ≤ 13 / 100 := by
  interval_cases s <;> norm_num [RunGasPot.prefac, RunGasKap.kap, RunGasKap.kapN]

theorem prefac_le_9_50 (s : ℕ) (h10 : 10 ≤ s) (h30 : s ≤ 30) :
    RunGasPot.prefac s ≤ 9 / 50 := by
  interval_cases s <;> norm_num [RunGasPot.prefac, RunGasKap.kap, RunGasKap.kapN]

theorem prefac_le_2_5 (s : ℕ) (h10 : 10 ≤ s) (h38 : s ≤ 38) :
    RunGasPot.prefac s ≤ 2 / 5 := by
  interval_cases s <;> norm_num [RunGasPot.prefac, RunGasKap.kap, RunGasKap.kapN]

theorem prefac_le_one (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) :
    RunGasPot.prefac s ≤ 1 := by
  interval_cases s <;> norm_num [RunGasPot.prefac, RunGasKap.kap, RunGasKap.kapN]

/-- Product of a list of real weights indexed by block sizes. -/
def listProd (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | c :: cs => g c * listProd g cs

theorem listProd_nonneg {g : ℕ → ℝ} (hg : ∀ c, 0 ≤ g c) : ∀ cs : List ℕ, 0 ≤ listProd g cs := by
  intro cs
  induction cs with
  | nil => simp [listProd]
  | cons c cs ih => exact mul_nonneg (hg c) ih

theorem listProd_append (g : ℕ → ℝ) (cs1 cs2 : List ℕ) :
    listProd g (cs1 ++ cs2) = listProd g cs1 * listProd g cs2 := by
  induction cs1 with
  | nil => simp [listProd]
  | cons c cs ih => simp [listProd, ih, mul_assoc]

/-- If every block weight `g c` is bounded by `runPot Lam kap c`, the product over blocks is bounded by `listPot`. -/
theorem listProd_le_listPot {Lam kap : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) {g : ℕ → ℝ}
    (hg0 : ∀ c, 0 ≤ g c) (hg : ∀ c, g c ≤ runPot Lam kap c) :
    ∀ cs : List ℕ, listProd g cs ≤ listPot Lam kap cs := by
  intro cs
  induction cs with
  | nil => simp [listProd, listPot]
  | cons c cs ih =>
    simp only [listProd, listPot]
    exact mul_le_mul (hg c) ih (listProd_nonneg hg0 cs) (runPot_nonneg hL hk c)

#print axioms block_pay_Xi
#print axioms Zrun_block_pay_Xi_kap
#print axioms Zrun_block_pay_Xi_real
#print axioms prefac_le_13_100
#print axioms prefac_le_9_50
#print axioms prefac_le_2_5
#print axioms prefac_le_one
#print axioms listProd_le_listPot
end
end BlockPay
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
