import Uniform2752FinalPProductRouteV2
import Uniform2752FinalPProductCellCommonV2
import Uniform2752QuietFeeMono

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators NNRat
noncomputable section

/-! ### Section 3: Lane-Clamp Inequalities and `laneTheta` / `blockThetaV2` Properties -/

theorem cl_step_mono (r : ℕ) (d : ℤ) : cl r d ≤ cl (r + 1) d := by
  by_cases hr : r = 0
  · subst hr
    rw [cl_zero]
    exact Nat.zero_le _
  · have heq : cl (r + 1) d = cl r (d + 1) := by
      unfold cl
      rw [if_neg (Nat.succ_ne_zero r), if_neg hr]
      have hcast : ((r + 1 : ℕ) : ℤ) + d = (r : ℤ) + (d + 1) := by push_cast; ring
      rw [hcast]
    rw [heq]
    exact cl_mono r (by omega)

theorem cl_cl_le (r v : ℕ) (h : ℤ) : cl (cl r (v : ℤ)) h ≤ cl r ((v : ℤ) + h) := by
  unfold cl
  split_ifs <;> omega

theorem laneTheta_mono_lane (q k_end : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    laneTheta q k_end r₁ ≤ laneTheta q k_end r₂ := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
    rw [h0]
    exact laneTheta_nonneg q k_end r₂
  · have hr₂ : r₂ ≠ 0 := by omega
    by_cases hk0 : k_end = 0
    · subst hk0
      unfold laneTheta
      rw [if_pos (Or.inr rfl), if_pos (Or.inr rfl)]
    · unfold laneTheta
      rw [if_neg (by tauto), if_neg (by tauto)]
      have hw : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
      have hU : 0 ≤ Load.unitCap 0 := Load.capPos 0
      have hbase : 0 ≤ (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
          ((k_end : ℚ) / (q : ℚ)) := by positivity
      have hpow : (2 : ℚ) ^ r₁ ≤ (2 : ℚ) ^ r₂ :=
        pow_le_pow_right₀ (by norm_num) h
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hbase) (by norm_num)

/-- Clamping the lane shift at `[0, 48]` never exceeds the unclipped `2^d`-scaled threshold. -/
theorem laneTheta_cl_le (q k_end r : ℕ) (d : ℤ) :
    laneTheta q k_end (cl r d) ≤ (2 : ℚ) ^ d * laneTheta q k_end r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [cl_zero]
    have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
    rw [h0, mul_zero]
  · by_cases hk0 : k_end = 0
    · subst hk0
      have h0 : ∀ r', laneTheta q 0 r' = 0 := fun r' => by
        unfold laneTheta; exact if_pos (Or.inr rfl)
      rw [h0, h0, mul_zero]
    · by_cases hcl0 : cl r d = 0
      · rw [hcl0]
        have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
        rw [h0]
        exact mul_nonneg (zpow_nonneg (by norm_num) d) (laneTheta_nonneg q k_end r)
      · have hcl_le : ((cl r d : ℕ) : ℤ) ≤ (r : ℤ) + d := by
          unfold cl at hcl0 ⊢
          rw [if_neg hr0] at hcl0 ⊢
          omega
        have hzpow : (2 : ℚ) ^ (cl r d) ≤ (2 : ℚ) ^ d * (2 : ℚ) ^ r := by
          have h1 : (2 : ℚ) ^ ((cl r d : ℕ) : ℤ) ≤ (2 : ℚ) ^ ((r : ℤ) + d) :=
            zpow_le_zpow_right₀ (by norm_num) hcl_le
          rw [zpow_natCast] at h1
          rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm ((2 : ℚ) ^ r)] at h1
          exact h1
        unfold laneTheta
        rw [if_neg (by tauto), if_neg (by tauto)]
        have hw : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
        have hU : 0 ≤ Load.unitCap 0 := Load.capPos 0
        have hbase : 0 ≤ (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
            ((k_end : ℚ) / (q : ℚ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hzpow hbase
        have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℚ) ≤ (2 : ℚ) ^ 16)
        refine hdiv.trans (le_of_eq ?_)
        ring

theorem stageFactor_nonneg (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (v : Word44) (j : ℕ) :
    0 ≤ Reentry.stageFactor k a v j := by
  unfold Reentry.stageFactor
  dsimp only
  split_ifs
  · exact mul_nonneg (sigma0_nonneg_root _) (chiQuota_nonneg _ _)
  · exact chiQuota_nonneg _ _
  · norm_num

theorem blockThetaV2_nonneg (k : Fin 3) (q : ℕ) (a : Fin q → Reentry.Core k)
    (v : Word44) (j r : ℕ) :
    0 ≤ blockThetaV2 k q a v j r := by
  unfold blockThetaV2
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg
      (mul_nonneg (laneTheta_nonneg q _ r) (zpow_nonneg (by norm_num) _))
      (stageFactor_nonneg k a v j)

theorem blockThetaV2_mono_lane (k : Fin 3) (q : ℕ) (a : Fin q → Reentry.Core k)
    (v : Word44) (j : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    blockThetaV2 k q a v j r₁ ≤ blockThetaV2 k q a v j r₂ := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    have h0 : blockThetaV2 k q a v j 0 = 0 := by
      unfold blockThetaV2; exact if_pos (Or.inl rfl)
    rw [h0]
    exact blockThetaV2_nonneg k q a v j r₂
  · have hr₂ : r₂ ≠ 0 := by omega
    unfold blockThetaV2
    dsimp only
    by_cases hf : Reentry.fullFrom (Reentry.routeOf k ∘ a) (Contacts.fromRoute v) j
    · rw [if_neg (by tauto), if_neg (by tauto)]
      have hfac : 0 ≤ ((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
          Reentry.stageFactor k a v j :=
        mul_nonneg (zpow_nonneg (by norm_num) _) (stageFactor_nonneg k a v j)
      have hl := laneTheta_mono_lane q
        ((Reentry.paths (Reentry.routeOf k ∘ a)).count ((Contacts.fromRoute v).cursor 44)) h
      calc
        laneTheta q _ r₁ * (2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ)) *
            Reentry.stageFactor k a v j
          = laneTheta q _ r₁ * (((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
              Reentry.stageFactor k a v j) := by ring
        _ ≤ laneTheta q _ r₂ * (((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
              Reentry.stageFactor k a v j) := mul_le_mul_of_nonneg_right hl hfac
        _ = laneTheta q _ r₂ * (2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ)) *
              Reentry.stageFactor k a v j := by ring
    · rw [if_pos (Or.inr hf), if_pos (Or.inr hf)]

/-! ### Section 4: Unconditional Nonnegativity, `AntiLane` of `CstPhysV2`, and Prefix Summation -/

/-- State-unconditional nonnegativity of exact offers (satisfied by `exactOffersOf` and `Oe6_16`). -/
def OffersNonneg (Oe : ExactOffers) : Prop :=
  ∀ j, j < 11 → ∀ s : Mix.State,
    0 ≤ Oe.exactPayment j s ∧
      ∀ it ∈ Oe.exactItems j s, 0 ≤ it.wt ∧ ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν

theorem exactOffersOf_nonneg (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ)
    (quota : ℕ → List (ℕ × ℕ × ℕ)) (eBank : CellCommon.EdgeBank) :
    OffersNonneg (CellCommon.exactOffersOf q u rad quota eBank) := by
  intro j _ s
  refine ⟨?_, ?_⟩
  · unfold CellCommon.exactOffersOf
    dsimp only
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro it hit
    unfold CellCommon.exactOffersOf at hit
    dsimp only at hit
    obtain ⟨tm, _, rfl⟩ := List.mem_map.mp hit
    refine ⟨?_, ?_⟩
    · unfold CellCommon.mkExactItemOf
      dsimp only
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro p hp ν
      unfold CellCommon.mkExactItemOf at hp
      dsimp only at hp
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      exact CellCommon.edgeVec_nonneg e ν

theorem cstPhysV2_nonneg_all (k : Fin 3) (q : ℕ) (Oe : ExactOffers)
    (hnn : OffersNonneg Oe) :
    ∀ (j : ℕ) (s : Mix.State) (r : ℕ), 0 ≤ CstPhysV2 k q Oe j s r := by
  have haux : ∀ m j, j + m = 11 → ∀ (s : Mix.State) (r : ℕ), 0 ≤ CstPhysV2 k q Oe j s r := by
    intro m
    induction m with
    | zero =>
        intro j hj s r
        have hj11 : j = 11 := by omega
        subst hj11
        rw [CstPhysV2_eleven]
        exact rawCstPhysV2_nonneg k q 11 s r
    | succ m ih =>
        intro j hj s r
        have hj11 : j < 11 := by omega
        by_cases hr : r ≤ 48
        · have hstep := CstPhysV2_step k q Oe hj11 s hr
          obtain ⟨hpay, hit⟩ := hnn j hj11 s
          have hnext := ih (j + 1) (by omega)
          have hS : 0 ≤ stepSum (CstPhysV2 k q Oe) (j + 1) r
              (Oe.exactPayment j s) (Oe.exactItems j s) := by
            unfold stepSum
            refine add_nonneg hpay (List.sum_nonneg ?_)
            intro x hx
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            obtain ⟨hw, hsucc⟩ := hit a ha
            unfold Item.value
            exact mul_nonneg hw (value_nonneg (j + 1) r a hw hsucc
              (fun pp _ r' _ => hnext pp.1 r'))
          rw [← hstep] at hS
          exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℚ) < 2 ^ 68)).mp hS
        · unfold CstPhysV2
          split_ifs with h11
          · obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
            rw [hrem]
            unfold cstPhysV2Aux
            simp [hr]
          · exact le_rfl
  intro j s r
  by_cases hj : j ≤ 11
  · exact haux (11 - j) j (by omega) s r
  · unfold CstPhysV2
    rw [if_neg hj]

theorem suffixScoreAtV2_anti_lane (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    suffixScoreAtV2 k a v j r₂ ≤ suffixScoreAtV2 k a v j r₁ := by
  let p := Reentry.routeOf k ∘ a
  have hth0 : 0 ≤ blockThetaV2 k q a v j r₁ := blockThetaV2_nonneg k q a v j r₁
  have hth_le : blockThetaV2 k q a v j r₁ ≤ blockThetaV2 k q a v j r₂ :=
    blockThetaV2_mono_lane k q a v j h
  change (suffixScoreAtV2 k a v j r₂ : ℚ) ≤ (suffixScoreAtV2 k a v j r₁ : ℚ)
  unfold suffixScoreAtV2
  dsimp only
  refine max_le (le_max_left 0 _) (le_trans ?_ (le_max_right 0 _))
  unfold Reentry.avg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ys _ => ?_) (Nat.cast_nonneg _)
  unfold Short2755.Primary.RateAudit.Law.ev
  refine Finset.sum_le_sum fun c _ => ?_
  dsimp only
  have hamt_nn : 0 ≤ suffixMass k a v j ys * (Reentry.guardData p).g v c :=
    mul_nonneg (Lanes.massPos _) ((Reentry.guardData p).obs v c)
  exact mul_le_mul_of_nonneg_left
    (Draw2754P.DiagLemmas.fee_antitone hth0 hth_le hamt_nn)
    ((Reentry.guardLaw (Fin q)).pos c)

theorem rawCstPhysV2_anti_lane (k : Fin 3) (q j : ℕ) (s : Mix.State)
    {r : ℕ} (hr : r < 48) :
    rawCstPhysV2 k q j s (r + 1) ≤ rawCstPhysV2 k q j s r := by
  unfold rawCstPhysV2
  by_cases hj : j ≤ 11
  · have hr1 : r + 1 ≤ 48 := by omega
    have hr0 : r ≤ 48 := by omega
    rw [if_pos ⟨hj, hr1⟩, if_pos ⟨hj, hr0⟩]
    dsimp only
    let W := (univ : Finset (WitnessV2 k q j)).filter (validWitnessV2 k q j s)
    let term (r' : ℕ) (w : WitnessV2 k q j) : ℚ≥0 :=
      (rhoNN ^ witnessNPend w) *
        (∑ a ∈ witnessSupport k w, suffixScoreAtV2 k a (Reentry.coreWord k w.1) j r') /
        witnessDen k w
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine NNRat.coe_le_coe.mpr (Finset.sup_le fun w hw => ?_)
    have hle_w : term (r + 1) w ≤ term r w := by
      refine NNRat.coe_le_coe.mp ?_
      dsimp only [term]
      push_cast
      refine div_le_div_of_nonneg_right ?_ (NNRat.coe_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (NNRat.coe_nonneg _) _)
      exact Finset.sum_le_sum fun a _ =>
        NNRat.coe_le_coe.mpr
          (suffixScoreAtV2_anti_lane k a (Reentry.coreWord k w.1) j (Nat.le_succ r))
    exact hle_w.trans (Finset.le_sup (f := term r) hw)
  · rw [if_neg (by tauto), if_neg (by tauto)]

/-- Unconditional `AntiLane` for `CstPhysV2 k q Oe` whenever `OffersNonneg Oe`. -/
theorem cstPhysV2_anti_all (k : Fin 3) (q : ℕ) (Oe : ExactOffers)
    (hnn : OffersNonneg Oe) :
    AntiLane (CstPhysV2 k q Oe) := by
  have haux : ∀ m j, j + m = 11 → ∀ (s : Mix.State) {r : ℕ}, r < 48 →
      CstPhysV2 k q Oe j s (r + 1) ≤ CstPhysV2 k q Oe j s r := by
    intro m
    induction m with
    | zero =>
        intro j hj s r hr
        have hj11 : j = 11 := by omega
        subst hj11
        rw [CstPhysV2_eleven, CstPhysV2_eleven]
        exact rawCstPhysV2_anti_lane k q 11 s hr
    | succ m ih =>
        intro j hj s r hr
        have hj11 : j < 11 := by omega
        have hr0 : r ≤ 48 := by omega
        have hr1 : r + 1 ≤ 48 := by omega
        have hstep0 := CstPhysV2_step k q Oe hj11 s hr0
        have hstep1 := CstPhysV2_step k q Oe hj11 s hr1
        obtain ⟨_, hit⟩ := hnn j hj11 s
        have hnext_le : ∀ (s' : Mix.State) {a b : ℕ}, a ≤ b → b ≤ 48 →
            CstPhysV2 k q Oe (j + 1) s' b ≤ CstPhysV2 k q Oe (j + 1) s' a := by
          intro s' a b hab hb48
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ n _ ihn =>
              exact (ih (j + 1) (by omega) s' (by omega)).trans (ihn (by omega))
        have hS :
            stepSum (CstPhysV2 k q Oe) (j + 1) (r + 1)
              (Oe.exactPayment j s) (Oe.exactItems j s) ≤
            stepSum (CstPhysV2 k q Oe) (j + 1) r
              (Oe.exactPayment j s) (Oe.exactItems j s) := by
          unfold stepSum
          refine add_le_add le_rfl (List.sum_le_sum ?_)
          intro it hit_mem
          obtain ⟨hwt, hsucc⟩ := hit it hit_mem
          unfold Item.value
          refine mul_le_mul_of_nonneg_left (List.sum_le_sum ?_) hwt
          intro p hp_mem
          unfold laneMix
          refine add_le_add le_rfl (Finset.sum_le_sum fun ν _ => ?_)
          exact mul_le_mul_of_nonneg_left
            (hnext_le p.1 (cl_step_mono r _) (cl_le (r + 1) _))
            (hsucc p hp_mem (ν + 1))
        rw [← hstep1, ← hstep0] at hS
        exact le_of_mul_le_mul_left hS (by positivity : (0 : ℚ) < (2 : ℚ) ^ 68)
  intro j s r hr
  by_cases hj : j ≤ 11
  · exact haux (11 - j) j (by omega) s hr
  · unfold CstPhysV2
    rw [if_neg hj, if_neg hj]

/-- Equation (8) summation-by-parts identity against prefix sums `C_m = ∑_{i ≤ m} c_i`. -/
theorem sum_mul_eq_sum_prefix (n : ℕ) (c y : ℕ → ℚ) :
    (∑ i ∈ Finset.range (n + 1), c i * y i) =
      (∑ i ∈ Finset.range (n + 1), c i) * y n +
        ∑ m ∈ Finset.range n,
          (∑ i ∈ Finset.range (m + 1), c i) * (y m - y (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ (fun i => c i * y i) (n + 1), ih,
        Finset.sum_range_succ (fun m => (∑ i ∈ Finset.range (m + 1), c i) * (y m - y (m + 1))) n,
        Finset.sum_range_succ c (n + 1)]
      ring

/-- Equation (8) prefix-sum domination for nonnegative weakly decreasing vectors `y`. -/
theorem sum_antitone_le_of_prefix_le (n : ℕ) (c d y : ℕ → ℚ)
    (hy_anti : ∀ m < n, y (m + 1) ≤ y m) (hy_nn : 0 ≤ y n)
    (hpref : ∀ m ≤ n,
      (∑ i ∈ Finset.range (m + 1), c i) ≤ ∑ i ∈ Finset.range (m + 1), d i) :
    (∑ i ∈ Finset.range (n + 1), c i * y i) ≤
      ∑ i ∈ Finset.range (n + 1), d i * y i := by
  rw [sum_mul_eq_sum_prefix n c y, sum_mul_eq_sum_prefix n d y]
  refine add_le_add (mul_le_mul_of_nonneg_right (hpref n le_rfl) hy_nn) ?_
  refine Finset.sum_le_sum fun m hm => ?_
  have hlt : m < n := Finset.mem_range.mp hm
  exact mul_le_mul_of_nonneg_right (hpref m hlt.le) (sub_nonneg.mpr (hy_anti m hlt))


end
end Uniform2754.ChainDetailed.Product
