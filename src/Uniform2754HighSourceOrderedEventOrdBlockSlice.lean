import Uniform2754HighSourceOrderedEventOrdBlockPay
/-!
Multi-block slice payment and telescoping date-step contraction bounds combining `OrdBlockPay`,
`OrdSliceAlg`, and `OrdRunGasPot`.  No `sorry`, no `native_decide`.  Additive, new names;
independent of the Site chain.

`kapR_41`, `one_le_kapR`, `kapR_le_of_le`   : monotonicity and terminal value `kapR 41 = 1`.
`listPot_kapR_telescope`                    : multi-step contraction `(kapR t / kapR s) ^ l.sum`.
`slicePot_abs_kapR_telescope`               : same contraction on polymorphic slice potentials.
`listPot_kapR_41_eq`, `slicePot_abs_kapR_41_eq`, `listPot_kapR_41_le` : terminal `s = 41` closed forms.
`listProd_le_slicePot_abs`                  : per-block product bounded by `slicePot_abs`.
`listProd_Zrun_le_listPot`                  : product of `LamR * Zrun` over blocks bounded by `listPot`.
`listProd_root_pay_le_listPot`, `listProd_root_pay_le_slicePot_abs` : 1 root-facing block paying `Xi`
                                              plus any list of non-root blocks bounded by `listPot`/`slicePot_abs`.
`Zrun_block_pay_band_15`, `Zrun_block_pay_band_30`, `Zrun_block_pay_band_38` : date-band payment corollaries.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace BlockSlice
noncomputable section

theorem kapR_41 : RunGasPot.kapR 41 = 1 := by
  unfold RunGasPot.kapR
  exact_mod_cast RunGasKap.kap_41

theorem one_le_kapR (s : ℕ) (h10 : 10 ≤ s) (h41 : s ≤ 41) : 1 ≤ RunGasPot.kapR s := by
  unfold RunGasPot.kapR
  exact_mod_cast RunGasPot.one_le_kap s h10 h41

theorem kapR_le_of_le {s t : ℕ} (h10 : 10 ≤ s) (hst : s ≤ t) (ht41 : t ≤ 41) :
    RunGasPot.kapR t ≤ RunGasPot.kapR s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k hsk ih =>
    exact (RunGasPot.kapR_step_le k (by omega) (by omega)).trans (ih (by omega))

theorem listPot_kapR_le_of_le {s t : ℕ} (h10 : 10 ≤ s) (hst : s ≤ t) (ht41 : t ≤ 41) (l : List ℕ) :
    listPot RunGasPot.LamR (RunGasPot.kapR t) l ≤ listPot RunGasPot.LamR (RunGasPot.kapR s) l :=
  listPot_mono_kap (zero_le_one.trans RunGasPot.one_le_LamR) (RunGasPot.kapR_nonneg t)
    (kapR_le_of_le h10 hst ht41) l

/-- Multi-step telescoping contraction for `listPot` across any dates `10 ≤ s ≤ t ≤ 41`. -/
theorem listPot_kapR_telescope {s t : ℕ} (h10 : 10 ≤ s) (hst : s ≤ t) (ht41 : t ≤ 41) (l : List ℕ) :
    listPot RunGasPot.LamR (RunGasPot.kapR t) l ≤
      (RunGasPot.kapR t / RunGasPot.kapR s) ^ l.sum * listPot RunGasPot.LamR (RunGasPot.kapR s) l := by
  have hkpos : 0 < RunGasPot.kapR s := lt_of_lt_of_le zero_lt_one (one_le_kapR s h10 (by omega))
  have heq : RunGasPot.kapR t ≤ (RunGasPot.kapR t / RunGasPot.kapR s) * RunGasPot.kapR s := by
    rw [div_mul_cancel₀ _ (ne_of_gt hkpos)]
  exact listPot_le_of_slack (zero_le_one.trans RunGasPot.one_le_LamR) hkpos.le
    (RunGasPot.kapR_nonneg t) heq l

/-- Multi-step telescoping contraction for `slicePot_abs` across any dates `10 ≤ s ≤ t ≤ 41`. -/
theorem slicePot_abs_kapR_telescope {α : Type*} {s t : ℕ} (h10 : 10 ≤ s) (hst : s ≤ t) (ht41 : t ≤ 41)
    {Xi : ℝ} (hXi : 1 ≤ Xi) (P : α → Prop) (S : Finset α) (l : List ℕ) :
    slicePot_abs RunGasPot.LamR (RunGasPot.kapR t) Xi P S l ≤
      (RunGasPot.kapR t / RunGasPot.kapR s) ^ l.sum *
        slicePot_abs RunGasPot.LamR (RunGasPot.kapR s) Xi P S l := by
  have hkpos : 0 < RunGasPot.kapR s := lt_of_lt_of_le zero_lt_one (one_le_kapR s h10 (by omega))
  have heq : RunGasPot.kapR t ≤ (RunGasPot.kapR t / RunGasPot.kapR s) * RunGasPot.kapR s := by
    rw [div_mul_cancel₀ _ (ne_of_gt hkpos)]
  exact slicePot_abs_le_of_slack (zero_le_one.trans RunGasPot.one_le_LamR)
    (RunGasPot.kapR_nonneg t) heq hXi P S l

theorem listPot_kapR_41_eq (l : List ℕ) :
    listPot RunGasPot.LamR (RunGasPot.kapR 41) l = RunGasPot.LamR ^ l.length := by
  rw [listPot_eq_pow, kapR_41, one_pow, mul_one]

theorem slicePot_abs_kapR_41_eq {α : Type*} (Xi : ℝ) (P : α → Prop) (S : Finset α) (l : List ℕ) :
    slicePot_abs RunGasPot.LamR (RunGasPot.kapR 41) Xi P S l =
      xiW_abs Xi P S * RunGasPot.LamR ^ l.length := by
  unfold slicePot_abs
  rw [listPot_kapR_41_eq]

theorem listPot_kapR_41_le (s : ℕ) (h10 : 10 ≤ s) (h41 : s ≤ 41) (l : List ℕ) :
    RunGasPot.LamR ^ l.length ≤
      (1 / RunGasPot.kapR s) ^ l.sum * listPot RunGasPot.LamR (RunGasPot.kapR s) l := by
  have h := listPot_kapR_telescope h10 h41 le_rfl l
  rwa [listPot_kapR_41_eq, kapR_41] at h

/-- Product of per-block weights bounded by `runPot` is also bounded by `slicePot_abs` when `1 ≤ Xi`. -/
theorem listProd_le_slicePot_abs {α : Type*} {Lam kap Xi : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap)
    (hXi : 1 ≤ Xi) (P : α → Prop) (S : Finset α) {g : ℕ → ℝ}
    (hg0 : ∀ c, 0 ≤ g c) (hg : ∀ c, g c ≤ runPot Lam kap c) (cs : List ℕ) :
    BlockPay.listProd g cs ≤ slicePot_abs Lam kap Xi P S cs := by
  have h1 := BlockPay.listProd_le_listPot hL hk hg0 hg cs
  have h2 : listPot Lam kap cs ≤ slicePot_abs Lam kap Xi P S cs := by
    unfold slicePot_abs
    have hxi := one_le_xiW_abs hXi P S
    have hlp := listPot_nonneg hL hk cs
    nlinarith
  exact h1.trans h2

/-- Per-block non-root weight `LamR * Zrun` for a run of `c` true sites. -/
def blockWt (s : ℕ) (w : ℚ) (c : ℕ) : ℝ :=
  RunGasPot.LamR *
    ((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ)

/-- Per-block root-facing weight paying an uncredited factor `Xi` on nonempty configurations. -/
def rootPayWt (s : ℕ) (w Xi : ℚ) (c : ℕ) : ℝ :=
  RunGasPot.LamR *
    (1 + (Xi : ℝ) *
      (((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) - 1))

theorem blockWt_nonneg (s : ℕ) {w : ℚ} (hw0 : 0 ≤ w) (c : ℕ) : 0 ≤ blockWt s w c := by
  unfold blockWt
  have hu : 0 ≤ w * RunGasKap.Lam := mul_nonneg hw0 (by norm_num [RunGasKap.Lam])
  have hzQ : 0 ≤ Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false :=
    Zrun_nonneg hu (RunGasKap.kap_nonneg (s + 1)) _ _
  have hzR : (0 : ℝ) ≤
      ((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) := by
    exact_mod_cast hzQ
  exact mul_nonneg (zero_le_one.trans RunGasPot.one_le_LamR) hzR

theorem rootPayWt_nonneg (s : ℕ) {w Xi : ℚ} (hw0 : 0 ≤ w) (hXi : 0 ≤ Xi) (c : ℕ) :
    0 ≤ rootPayWt s w Xi c := by
  unfold rootPayWt
  have hu : 0 ≤ w * RunGasKap.Lam := mul_nonneg hw0 (by norm_num [RunGasKap.Lam])
  have hz1Q : 1 ≤ Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false :=
    one_le_Zrun hu (RunGasKap.kap_nonneg (s + 1)) _ _
  have hz1R : (1 : ℝ) ≤
      ((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) := by
    exact_mod_cast hz1Q
  have hXiR : (0 : ℝ) ≤ (Xi : ℝ) := by exact_mod_cast hXi
  have hinner : 0 ≤ 1 + (Xi : ℝ) *
      (((Zrun (w * RunGasKap.Lam) (RunGasKap.kap (s + 1)) (List.replicate c true) false : ℚ) : ℝ) - 1) := by
    nlinarith
  exact mul_nonneg (zero_le_one.trans RunGasPot.one_le_LamR) hinner

theorem blockWt_le_runPot (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (c : ℕ) :
    blockWt s w c ≤ runPot RunGasPot.LamR (RunGasPot.kapR s) c := by
  have h := RunGasPot.Zrun_cast_mul_Lam_le_runPot s h10 h40 hw0 hw (List.replicate c true)
  simpa [blockWt] using h

/-- Product of non-root `blockWt` over a list of block sizes is bounded by `listPot`. -/
theorem listProd_Zrun_le_listPot (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (cs : List ℕ) :
    BlockPay.listProd (blockWt s w) cs ≤ listPot RunGasPot.LamR (RunGasPot.kapR s) cs :=
  BlockPay.listProd_le_listPot (zero_le_one.trans RunGasPot.one_le_LamR)
    (RunGasPot.kapR_nonneg s) (blockWt_nonneg s hw0) (blockWt_le_runPot s h10 h40 hw0 hw) cs

/-- One root-facing block paying `Xi` times any list of non-root blocks is bounded by `listPot`. -/
theorem listProd_root_pay_le_listPot (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi : 0 ≤ Xi) (hpay : Xi * RunGasPot.prefac s ≤ 1)
    (c0 : ℕ) (cs : List ℕ) :
    rootPayWt s w Xi c0 * BlockPay.listProd (blockWt s w) cs ≤
      listPot RunGasPot.LamR (RunGasPot.kapR s) (c0 :: cs) := by
  simp only [listPot]
  have h0 : rootPayWt s w Xi c0 ≤ runPot RunGasPot.LamR (RunGasPot.kapR s) c0 :=
    BlockPay.Zrun_block_pay_Xi_real s h10 h40 hw0 hw hXi hpay c0
  have hrest := listProd_Zrun_le_listPot s h10 h40 hw0 hw cs
  exact mul_le_mul h0 hrest
    (BlockPay.listProd_nonneg (blockWt_nonneg s hw0) cs)
    (runPot_nonneg (zero_le_one.trans RunGasPot.one_le_LamR) (RunGasPot.kapR_nonneg s) c0)

/-- Polymorphic slice-potential version of `listProd_root_pay_le_listPot` for any `1 ≤ Xi'`. -/
theorem listProd_root_pay_le_slicePot_abs {α : Type*} (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40)
    {w Xi : ℚ} (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi : 0 ≤ Xi)
    (hpay : Xi * RunGasPot.prefac s ≤ 1) {Xi' : ℝ} (hXi' : 1 ≤ Xi')
    (P : α → Prop) (S : Finset α) (c0 : ℕ) (cs : List ℕ) :
    rootPayWt s w Xi c0 * BlockPay.listProd (blockWt s w) cs ≤
      slicePot_abs RunGasPot.LamR (RunGasPot.kapR s) Xi' P S (c0 :: cs) := by
  have h1 := listProd_root_pay_le_listPot s h10 h40 hw0 hw hXi hpay c0 cs
  have h2 : listPot RunGasPot.LamR (RunGasPot.kapR s) (c0 :: cs) ≤
      slicePot_abs RunGasPot.LamR (RunGasPot.kapR s) Xi' P S (c0 :: cs) := by
    unfold slicePot_abs
    have hxi := one_le_xiW_abs hXi' P S
    have hlp := listPot_nonneg (zero_le_one.trans RunGasPot.one_le_LamR)
      (RunGasPot.kapR_nonneg s) (c0 :: cs)
    nlinarith
  exact h1.trans h2

/-- Date-band corollary (`s = 10..15`): any `0 ≤ Xi ≤ 100/13` is paid by the root-facing block. -/
theorem Zrun_block_pay_band_15 (s : ℕ) (h10 : 10 ≤ s) (h15 : s ≤ 15) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi0 : 0 ≤ Xi) (hXi : Xi ≤ 100 / 13)
    (c0 : ℕ) (cs : List ℕ) :
    rootPayWt s w Xi c0 * BlockPay.listProd (blockWt s w) cs ≤
      listPot RunGasPot.LamR (RunGasPot.kapR s) (c0 :: cs) := by
  have hp := BlockPay.prefac_le_13_100 s h10 h15
  have hpay : Xi * RunGasPot.prefac s ≤ 1 := by
    have hp0 := (BlockPay.prefac_pos s h10 (by omega)).le
    nlinarith
  exact listProd_root_pay_le_listPot s h10 (by omega) hw0 hw hXi0 hpay c0 cs

/-- Date-band corollary (`s = 10..30`): any `0 ≤ Xi ≤ 50/9` is paid by the root-facing block. -/
theorem Zrun_block_pay_band_30 (s : ℕ) (h10 : 10 ≤ s) (h30 : s ≤ 30) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi0 : 0 ≤ Xi) (hXi : Xi ≤ 50 / 9)
    (c0 : ℕ) (cs : List ℕ) :
    rootPayWt s w Xi c0 * BlockPay.listProd (blockWt s w) cs ≤
      listPot RunGasPot.LamR (RunGasPot.kapR s) (c0 :: cs) := by
  have hp := BlockPay.prefac_le_9_50 s h10 h30
  have hpay : Xi * RunGasPot.prefac s ≤ 1 := by
    have hp0 := (BlockPay.prefac_pos s h10 (by omega)).le
    nlinarith
  exact listProd_root_pay_le_listPot s h10 (by omega) hw0 hw hXi0 hpay c0 cs

/-- Date-band corollary (`s = 10..38`): any `0 ≤ Xi ≤ 5/2` is paid by the root-facing block. -/
theorem Zrun_block_pay_band_38 (s : ℕ) (h10 : 10 ≤ s) (h38 : s ≤ 38) {w Xi : ℚ}
    (hw0 : 0 ≤ w) (hw : w ≤ RunGasKap.wbar) (hXi0 : 0 ≤ Xi) (hXi : Xi ≤ 5 / 2)
    (c0 : ℕ) (cs : List ℕ) :
    rootPayWt s w Xi c0 * BlockPay.listProd (blockWt s w) cs ≤
      listPot RunGasPot.LamR (RunGasPot.kapR s) (c0 :: cs) := by
  have hp := BlockPay.prefac_le_2_5 s h10 h38
  have hpay : Xi * RunGasPot.prefac s ≤ 1 := by
    have hp0 := (BlockPay.prefac_pos s h10 (by omega)).le
    nlinarith
  exact listProd_root_pay_le_listPot s h10 (by omega) hw0 hw hXi0 hpay c0 cs

#print axioms kapR_le_of_le
#print axioms listPot_kapR_telescope
#print axioms slicePot_abs_kapR_telescope
#print axioms listPot_kapR_41_eq
#print axioms slicePot_abs_kapR_41_eq
#print axioms listPot_kapR_41_le
#print axioms listProd_le_slicePot_abs
#print axioms listProd_Zrun_le_listPot
#print axioms listProd_root_pay_le_listPot
#print axioms listProd_root_pay_le_slicePot_abs
#print axioms Zrun_block_pay_band_15
#print axioms Zrun_block_pay_band_30
#print axioms Zrun_block_pay_band_38
end
end BlockSlice
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
