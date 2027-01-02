import Uniform2752FinalPProductRootV2
import Uniform2752FinalPCstDefsV2
import Uniform2752FinalPModelTerm

/-!
Statement and proofs; built by the lead before landing.

Statement first. Route-share bound within a root site and reduction of the root-fiber
expectation `fee1 (nuLawProd ...) (ZProd ...) (Th (t16Of k) r)` to conditional root-history
means of `suffixScoreAtV2` (sections 3 and 4 of the root-share reduction):
* `routeShare` and `sum_routeShare_le_prodSiteShare`:
  assigning each full core `z` starting at `s₀` the share
  `((k_end : ℚ) / q) * 2 ^ (-suffixEntries k a (coreWord k z) 0) * stageFactor k a (coreWord k z) 0`
  yields `∑ z ∈ univ.filter (·.1 = s₀), routeShare k a z ≤ Reentry.prodSiteShare k a s₀`
  via vanishing of the first four `added` increments (`t = 0..3`), `exactCredit`, and `creditSum`;
* `routeShare_threshold_eq`: for `k.val = 0 ∨ k.val = 1`, `0 < q`, and `0 < Load.unitCap 0`,
  `(routeShare k a z * Reentry.Th (CellCommon.t16Of k) r) /
     (Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)) =
   blockThetaV2 k q a (Reentry.coreWord k z) 0 r`;
* `fee1_nuLawProd_le_rootHistoryBound`: any uniform bound `D ≥ 0` on the conditional mean of
  `(suffixScoreAtV2 k a (coreWord k z) 0 r : ℚ)` over `a ∈ coreSetFiber k q z.1 K`
  (for fixed target `z : Core k` and root-helper set `K : Finset (Fin q)` with `K.card = j.val + 1`)
  implies
  `Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
     (Reentry.Th (CellCommon.t16Of k) r) ≤ (Load.unitCap k / (Event.width k : ℚ)) * D`;
* `rootCost_of_stepBound` and `scalarRootBound_of_linearBound`: direct specializations
  giving the `CellTableCV2.bounds` `rootCost` inequality (on `j.val < 8`) and
  `CellCommon.ScalarRootBound` (on `¬ (j.val < 8)` at `r = 0`).
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-! ### Prefix-Suffix Decomposition of `Bits 44` and Vanishing of Initial Increments -/

/-- Concatenate a 4-bit prefix and a 40-bit suffix into a 44-bit direction word. -/
def joinBits4_40 (b₄ : Reentry.Bits 4) (b₄₀ : Reentry.Bits 40) : Reentry.Bits 44 :=
  fun i : Fin 44 =>
    if h : i.val < 4 then b₄ ⟨i.val, h⟩
    else b₄₀ ⟨i.val - 4, by have := i.isLt; omega⟩

/-- Equivalence `Bits 44 ≃ Bits 4 × Bits 40`. -/
def splitBits44 : Reentry.Bits 44 ≃ Reentry.Bits 4 × Reentry.Bits 40 where
  toFun b :=
    (fun i : Fin 4 => b ⟨i.val, lt_trans i.isLt (by norm_num)⟩,
     fun j : Fin 40 => b ⟨4 + j.val, by have := j.isLt; omega⟩)
  invFun p := joinBits4_40 p.1 p.2
  left_inv b := by
    funext i
    unfold joinBits4_40
    dsimp only
    by_cases h : i.val < 4
    · exact (dif_pos h).trans (congrArg b (Fin.ext rfl))
    · exact (dif_neg h).trans (congrArg b (Fin.ext (by dsimp only; omega)))
  right_inv p := by
    apply Prod.ext
    · funext i
      unfold joinBits4_40
      dsimp only
      exact (dif_pos i.isLt).trans (congrArg p.1 (Fin.ext rfl))
    · funext j
      unfold joinBits4_40
      dsimp only
      have hj : ¬ (4 + j.val < 4) := by omega
      exact (dif_neg hj).trans (congrArg p.2 (Fin.ext (by dsimp only; omega)))

private theorem corePrefix4_joinBits (k : Fin 3) (s₀ : Fin (Event.width k))
    (b₄ : Reentry.Bits 4) (b₄₀ : Reentry.Bits 40) :
    corePrefix4 k (s₀, joinBits4_40 b₄ b₄₀) = (s₀, b₄) := by
  apply Prod.ext
  · rfl
  · funext i
    unfold corePrefix4 joinBits4_40
    dsimp only
    rw [dif_pos i.isLt]

private theorem joinBits_cursor4_eq (k : Fin 3) (s₀ : Fin (Event.width k))
    (b₄ : Reentry.Bits 4) (b₄₀ : Reentry.Bits 40) :
    (Contacts.fromRoute (Reentry.coreWord k (s₀, joinBits4_40 b₄ b₄₀))).cursor 4 =
      Reentry.prefixCursor4 k s₀ b₄ := by
  apply Prod.ext
  · rfl
  · change (Reentry.routeOf k (s₀, joinBits4_40 b₄ b₄₀)).site 4 =
      (Reentry.prefixCursor4 k s₀ b₄).2
    exact (routeOf_site4_eq_prefixCursor4_iff k (s₀, joinBits4_40 b₄ b₄₀) s₀ b₄).mpr
      (corePrefix4_joinBits k s₀ b₄ b₄₀)

private theorem joinBits_agrees40 (k : Fin 3) (s₀ : Fin (Event.width k))
    (b₄ : Reentry.Bits 4) (b₄₀ : Reentry.Bits 40) :
    ∀ j : Fin 40,
      b₄₀ j = (Contacts.fromRoute (Reentry.coreWord k (s₀, joinBits4_40 b₄ b₄₀))).dir (4 + j.val) := by
  intro j
  change b₄₀ j = (Reentry.routeOf k (s₀, joinBits4_40 b₄ b₄₀)).dir (4 + j.val)
  unfold Reentry.routeOf joinBits4_40
  dsimp only
  have h44 : 4 + j.val < 44 := by have := j.isLt; omega
  have hn4 : ¬ (4 + j.val < 4) := by omega
  rw [dif_pos h44, dif_neg hn4]
  exact (congrArg b₄₀ (Fin.ext (by dsimp only; omega))).symm

private theorem step_site_eq_of_lt1024 {x y : Site} (hx : x.val < 1024) (hy : y.val < 1024)
    {b1 b2 : Bool} (h : step x b1 = step y b2) : x = y := by
  have hv : (step x b1).val = (step y b2).val := congrArg Fin.val h
  have hb1 : b1.toNat ≤ 1 := by cases b1 <;> norm_num
  have hb2 : b2.toNat ≤ 1 := by cases b2 <;> norm_num
  change (2 * x.val + b1.toNat) % 2049 = (2 * y.val + b2.toNat) % 2049 at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  apply Fin.ext
  omega

private theorem routeOf_site_lt1024 (k : Fin 3) (x : Reentry.Core k) {t : ℕ} (ht : t < 4) :
    ((Reentry.routeOf k x).site t).val < 1024 := by
  have hp := Reentry.position (Reentry.routeOf k x) 0 t
  rw [Nat.zero_add, (Reentry.canonical k).1 x] at hp
  have hx64 : x.1.val < 64 := lt_of_lt_of_le x.1.isLt (Event.limits k).2
  have hpow : 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have he : Reentry.encode t (Reentry.read (Reentry.routeOf k x) 0 t) < 2 ^ t :=
    Reentry.small t _
  have hsum : x.1.val * 2 ^ t +
      Reentry.encode t (Reentry.read (Reentry.routeOf k x) 0 t) < 1024 := by
    have hp8 : 2 ^ 3 = 8 := by norm_num
    have hmul : x.1.val * 2 ^ t ≤ 63 * 8 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [hp, Nat.mod_eq_of_lt (by omega)]
  exact hsum

/-- All four initial `added` increments (`t = 0, 1, 2, 3`) vanish on core routes. -/
theorem added_lt_four_eq_zero (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (z : Reentry.Core k) {t : ℕ} (ht : t < 4) :
    added (Reentry.paths (Reentry.routeOf k ∘ a)).count advance
      ((Contacts.fromRoute (Reentry.coreWord k z)).cursor t) = 0 := by
  let p := Reentry.routeOf k ∘ a
  let w := Contacts.fromRoute (Reentry.coreWord k z)
  rw [Tapes.increments]
  refine Finset.sum_eq_zero fun h _ => ?_
  unfold Tapes.incoming
  have hc1 : (w.cursor t).1 = t := rfl
  have hc2 : (w.cursor t).2 = (Reentry.routeOf k z).site t := rfl
  have hpos_t : (Reentry.paths p).pos h t = (Reentry.routeOf k (a h)).site t := rfl
  have hpos_t1 : (Reentry.paths p).pos h (t + 1) =
      step ((Reentry.routeOf k (a h)).site t) ((Reentry.routeOf k (a h)).dir t) :=
    (Reentry.routeOf k (a h)).follows t
  rw [hc1, hc2, hpos_t, hpos_t1]
  by_cases heq : (Reentry.routeOf k (a h)).site t = (Reentry.routeOf k z).site t
  · exact if_pos heq
  · rw [if_neg heq]
    refine if_neg ?_
    intro hor
    have hx := routeOf_site_lt1024 k (a h) ht
    have hy := routeOf_site_lt1024 k z ht
    rcases hor with hfalse | htrue
    · exact heq (step_site_eq_of_lt1024 hx hy hfalse)
    · exact heq (step_site_eq_of_lt1024 hx hy htrue)

private theorem ico_zero_eq_range (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_range, Nat.zero_le, true_and]

private theorem sum_blocks_four (F : ℕ → ℕ) :
    ∀ n : ℕ, (∑ b ∈ Finset.range n, ∑ d ∈ Finset.range 4, F (4 * b + d)) =
      ∑ t ∈ Finset.range (4 * n), F t
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_blocks_four F n,
        show 4 * (n + 1) = 4 * n + 4 by omega, Finset.sum_range_add]

private theorem suffixEntries_zero_eq_entries40 (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (s₀ : Fin (Event.width k))
    (b₄ : Reentry.Bits 4) (b₄₀ : Reentry.Bits 40) :
    Reentry.suffixEntries k a (Reentry.coreWord k (s₀, joinBits4_40 b₄ b₄₀)) 0 =
      entries (Reentry.paths (Reentry.routeOf k ∘ a)).count advance 40
        (Reentry.prefixCursor4 k s₀ b₄) b₄₀ := by
  let z : Reentry.Core k := (s₀, joinBits4_40 b₄ b₄₀)
  let v := Reentry.coreWord k z
  let w := Contacts.fromRoute v
  let p := Reentry.routeOf k ∘ a
  let F (t : ℕ) : ℕ := added (Reentry.paths p).count advance (w.cursor t)
  change (∑ b ∈ Finset.Ico 0 11, ∑ d ∈ Finset.range 4, F (4 * b + d)) = _
  rw [ico_zero_eq_range, sum_blocks_four F 11,
    show 4 * 11 = 4 + 40 by norm_num, Finset.sum_range_add]
  have h0 : (∑ t ∈ Finset.range 4, F t) = 0 :=
    Finset.sum_eq_zero fun t ht => added_lt_four_eq_zero k a z (Finset.mem_range.mp ht)
  rw [h0, zero_add, ← joinBits_cursor4_eq k s₀ b₄ b₄₀]
  exact (Contacts.entrySum (Reentry.paths p) w 4 b₄₀ (joinBits_agrees40 k s₀ b₄ b₄₀)).symm

/-! ### Route Shares Within a Root Site and `∑_{z.1 = s₀} routeShare ≤ prodSiteShare` -/

/-- Route threshold share `π_z` assigned to core `z` under helper tuple `a`. -/
def routeShare (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) (z : Reentry.Core k) : ℚ :=
  let p := Reentry.routeOf k ∘ a
  let v := Reentry.coreWord k z
  if Reentry.fullFrom p (Contacts.fromRoute v) 0 then
    let k_end := (Reentry.paths p).count ((Contacts.fromRoute v).cursor 44)
    ((k_end : ℚ) / (q : ℚ)) * ((2 : ℚ) ^ (-(Reentry.suffixEntries k a v 0 : ℤ))) *
      Reentry.stageFactor k a v 0
  else 0

theorem chiQuota_nonneg (q τ : ℕ) : 0 ≤ Reentry.chiQuota q τ := by
  unfold Reentry.chiQuota
  exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

theorem routeShare_nonneg (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (z : Reentry.Core k) :
    0 ≤ routeShare k a z := by
  unfold routeShare
  dsimp only
  split_ifs
  · have h1 : (0 : ℚ) ≤
        (((Reentry.paths (Reentry.routeOf k ∘ a)).count
          ((Contacts.fromRoute (Reentry.coreWord k z)).cursor 44) : ℕ) : ℚ) / (q : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (0 : ℚ) ≤
        (2 : ℚ) ^ (-(Reentry.suffixEntries k a (Reentry.coreWord k z) 0 : ℤ)) :=
      zpow_nonneg (by norm_num) _
    have h3 : (0 : ℚ) ≤ Reentry.stageFactor k a (Reentry.coreWord k z) 0 := by
      unfold Reentry.stageFactor
      dsimp only
      rw [if_pos rfl]
      exact mul_nonneg (sigma0_nonneg_root _) (chiQuota_nonneg _ _)
    exact mul_nonneg (mul_nonneg h1 h2) h3
  · exact le_rfl

private theorem sum_filter_core_fst {β : Type} [AddCommMonoid β]
    (k : Fin 3) (s₀ : Fin (Event.width k)) (f : Reentry.Core k → β) :
    (∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀), f z) =
      ∑ b : Reentry.Bits 44, f (s₀, b) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  dsimp only
  have h1 : ∀ s : Fin (Event.width k),
      (∑ b : Reentry.Bits 44, if s = s₀ then f (s, b) else 0) =
        if s = s₀ then ∑ b : Reentry.Bits 44, f (s, b) else 0 := by
    intro s
    by_cases hs : s = s₀
    · rw [if_pos hs]
      exact Finset.sum_congr rfl fun b _ => if_pos hs
    · rw [if_neg hs]
      exact Finset.sum_eq_zero fun b _ => if_neg hs
  have hs0 : s₀ = s₀ := rfl
  rw [Finset.sum_congr rfl fun s _ => h1 s,
    Finset.sum_eq_single s₀ (fun s _ hne => if_neg hne)
      (fun hna => (hna (Finset.mem_univ s₀)).elim),
    if_pos hs0]

/-- Route shares starting at `s₀` sum to at most `Reentry.prodSiteShare k a s₀`. -/
theorem sum_routeShare_le_prodSiteShare (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (s₀ : Fin (Event.width k)) :
    (∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀), routeShare k a z) ≤
      Reentry.prodSiteShare k a s₀ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hdiv0 : ∀ n : ℕ, (n : ℚ) / ((0 : ℕ) : ℚ) = 0 :=
      fun n => by rw [Nat.cast_zero, div_zero]
    have hzero : ∀ z : Reentry.Core k, routeShare k a z = 0 := by
      intro z
      unfold routeShare
      dsimp only
      split_ifs
      · rw [hdiv0, zero_mul, zero_mul]
      · rfl
    rw [Finset.sum_eq_zero fun z _ => hzero z]
    exact prodSiteShare_nonneg_root k a s₀
  · rw [sum_filter_core_fst, ← splitBits44.symm.sum_comp, Fintype.sum_prod_type]
    let p := Reentry.routeOf k ∘ a
    have hq_ne : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    have hchi : Reentry.chiQuota q (Reentry.tau4 k a) / (q : ℚ) =
        16 / ((q : ℚ) + 30 * (Reentry.tau4 k a : ℚ)) := by
      unfold Reentry.chiQuota
      rw [mul_div_right_comm, mul_div_cancel_right₀ _ hq_ne]
    unfold Reentry.prodSiteShare
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b₄ _ => ?_
    let c₄ := Reentry.prefixCursor4 k s₀ b₄
    let factor : ℚ :=
      (16 / ((q : ℚ) + 30 * (Reentry.tau4 k a : ℚ))) *
        Reentry.sigma0 (Reentry.depth4Count k a s₀ b₄)
    have hfac_nn : 0 ≤ factor :=
      mul_nonneg
        (div_nonneg (by norm_num)
          (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
        (sigma0_nonneg_root _)
    have hterm : ∀ b₄₀ : Reentry.Bits 40,
        routeShare k a (s₀, splitBits44.symm (b₄, b₄₀)) ≤
          factor * credit (Reentry.paths p).count advance 40 c₄ b₄₀ := by
      intro b₄₀
      change routeShare k a (s₀, joinBits4_40 b₄ b₄₀) ≤ _
      let z : Reentry.Core k := (s₀, joinBits4_40 b₄ b₄₀)
      let v := Reentry.coreWord k z
      let w := Contacts.fromRoute v
      unfold routeShare
      dsimp only
      by_cases hf : Reentry.fullFrom p w 0
      · rw [if_pos hf]
        have hact : active (Reentry.paths p).count advance 40 (w.cursor 4) b₄₀ := by
          rw [Reentry.activePhysical p w 4 b₄₀ (joinBits_agrees40 k s₀ b₄ b₄₀)]
          intro t h1 h2
          exact hf t (Nat.zero_le _) (by omega)
        have hcr := exactCredit (Reentry.paths p).count advance 40 (w.cursor 4) b₄₀ hact
        rw [Reentry.finalPhysical w 4 b₄₀ (joinBits_agrees40 k s₀ b₄ b₄₀),
          show 4 + 40 = 44 by norm_num] at hcr
        have hc4 : w.cursor 4 = c₄ := joinBits_cursor4_eq k s₀ b₄ b₄₀
        rw [hc4] at hcr
        have hent : Reentry.suffixEntries k a v 0 =
            entries (Reentry.paths p).count advance 40 c₄ b₄₀ :=
          suffixEntries_zero_eq_entries40 k a s₀ b₄ b₄₀
        have hsf : Reentry.stageFactor k a v 0 =
            Reentry.sigma0 (Reentry.depth4Count k a s₀ b₄) *
              Reentry.chiQuota q (Reentry.tau4 k a) := by
          unfold Reentry.stageFactor
          dsimp only
          rw [if_pos rfl, hc4]
          rfl
        have hzpow :
            (((Reentry.paths p).count (w.cursor 44) : ℕ) : ℚ) *
              (2 : ℚ) ^ (-(Reentry.suffixEntries k a v 0 : ℤ)) =
            credit (Reentry.paths p).count advance 40 c₄ b₄₀ := by
          rw [hent, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← hcr]
        have halg :
            ((((Reentry.paths p).count (w.cursor 44) : ℕ) : ℚ) / (q : ℚ)) *
              ((2 : ℚ) ^ (-(Reentry.suffixEntries k a v 0 : ℤ))) *
              Reentry.stageFactor k a v 0 =
            factor * ((((Reentry.paths p).count (w.cursor 44) : ℕ) : ℚ) *
              (2 : ℚ) ^ (-(Reentry.suffixEntries k a v 0 : ℤ))) := by
          rw [hsf]
          dsimp only [factor]
          rw [← hchi]
          ring
        rw [halg, hzpow]
      · rw [if_neg hf]
        exact mul_nonneg hfac_nn (creditNN _ _ 40 c₄ b₄₀)
    refine (Finset.sum_le_sum fun b₄₀ _ => hterm b₄₀).trans ?_
    rw [← Finset.mul_sum]
    have hcs : ∑ b₄₀ : Reentry.Bits 40, credit (Reentry.paths p).count advance 40 c₄ b₄₀ ≤
        (Reentry.depth4Count k a s₀ b₄ : ℚ) :=
      creditSum (Reentry.paths p).count advance 40 c₄
    have hmul := mul_le_mul_of_nonneg_left hcs hfac_nn
    refine hmul.trans (le_of_eq ?_)
    unfold Reentry.omega4
    dsimp only [factor]
    ring

/-! ### Unit-Cap Normalization, Fee Splitting, and Root-Fiber Expectation Bound -/

theorem unitCap_rel {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1) :
    Load.unitCap k = (if k.val = 0 then (1 : ℚ) else 820 / 745) * Load.unitCap 0 := by
  rcases hk with h0 | h1
  · have hk0 : k = 0 := Fin.ext h0
    subst hk0
    rw [if_pos h0, one_mul]
  · have hk1 : k = 1 := Fin.ext h1
    subst hk1
    have hs1 : Distinct.Reweighted.slots 1 = 820 / 29 := by
      unfold Distinct.Reweighted.slots
      have h10 : (1 : Fin 3) ≠ 0 := by intro e; exact absurd (congrArg Fin.val e) (by norm_num)
      rw [if_neg h10, if_pos rfl]
    have hs0 : Distinct.Reweighted.slots 0 = 745 / 29 := by
      unfold Distinct.Reweighted.slots
      rw [if_pos rfl]
    have h10_val : ¬ ((1 : Fin 3).val = 0) := by norm_num
    unfold Load.unitCap Distinct.Reweighted.rate
    rw [hs1, hs0, if_neg h10_val]
    ring

/-- Sub-probability threshold fee splitting with positive amount scale `x > 0`. -/
theorem fee_subsum_scaled {J : Type} [Fintype J] {θ S x : ℚ}
    (hθ : 0 ≤ θ) (hx : 0 < x)
    (π A : J → ℚ) (hπ : ∀ j, 0 ≤ π j) (hA : ∀ j, 0 ≤ A j)
    (hsum : ∑ j, π j ≤ S) :
    Moment.fee (S * θ) (x * ∑ j, A j) ≤
      x * ∑ j, Moment.fee ((π j * θ) / x) (A j) := by
  let S' : ℚ := ∑ j, π j
  have hS' : 0 ≤ S' := Finset.sum_nonneg fun j _ => hπ j
  have hXA : 0 ≤ x * ∑ j, A j := mul_nonneg hx.le (Finset.sum_nonneg fun j _ => hA j)
  have hanti : Moment.fee (S * θ) (x * ∑ j, A j) ≤ Moment.fee (S' * θ) (x * ∑ j, A j) :=
    Draw2754P.DiagLemmas.fee_antitone (mul_nonneg hS' hθ)
      (mul_le_mul_of_nonneg_right hsum hθ) hXA
  refine hanti.trans ?_
  rcases (mul_nonneg hS' hθ).eq_or_lt with h0 | hpos
  · have h0' : S' * θ = 0 := h0.symm
    rw [h0', Draw2754P.DiagLemmas.fee_zero hXA]
    have hterm0 : ∀ j : J, (π j * θ) / x = 0 := by
      intro j
      have hle : π j * θ ≤ S' * θ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := π) (fun i _ => hπ i) (Finset.mem_univ j)) hθ
      have hge : 0 ≤ π j * θ := mul_nonneg (hπ j) hθ
      have hj0 : π j * θ = 0 := by linarith
      rw [hj0, zero_div]
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm0 j, Draw2754P.DiagLemmas.fee_zero (hA j)]
  · rw [Finset.mul_sum]
    have hsp := Draw2754P.DiagLemmas.fee_split hpos
      (fun j => π j * θ) (fun j => x * A j)
      (fun j => mul_nonneg (hπ j) hθ)
      (fun j => mul_nonneg hx.le (hA j))
      (by rw [← Finset.sum_mul])
    refine hsp.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsc := Draw2754P.FeeShare.fee_scale
      (c := x) (b := (π j * θ) / x) (x := A j) hx
    rw [mul_div_cancel₀ _ hx.ne'] at hsc
    exact hsc

/-- Exact lane-threshold matching `(routeShare * Th (t16Of k) r) / x = blockThetaV2 ... 0 r`
    for `k ∈ {0, 1}` (`u ∈ {16, 32}`). -/
theorem routeShare_threshold_eq {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq : 0 < q) (hU0 : 0 < Load.unitCap 0)
    (a : Fin q → Reentry.Core k) (z : Reentry.Core k) (r : ℕ) :
    (routeShare k a z * Reentry.Th (CellCommon.t16Of k) r) /
      (Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)) =
    blockThetaV2 k q a (Reentry.coreWord k z) 0 r := by
  let p := Reentry.routeOf k ∘ a
  let v := Reentry.coreWord k z
  by_cases hr0 : r = 0
  · subst hr0
    unfold Reentry.Th blockThetaV2
    rw [if_pos rfl, if_pos (Or.inl rfl), mul_zero, zero_div]
  · by_cases hf : Reentry.fullFrom p (Contacts.fromRoute v) 0
    · have hf11 : Reentry.fullFrom p (Contacts.fromRoute v) 11 :=
        fun t h1 h2 => hf t (Nat.zero_le _) h2
      have hk_ne : (Reentry.paths p).count ((Contacts.fromRoute v).cursor 44) ≠ 0 :=
        (fullFrom_eleven_iff p v).mp hf11
      have hcond1 : ¬ (r = 0 ∨ ¬ Reentry.fullFrom p (Contacts.fromRoute v) 0) := by tauto
      have hcond2 : ¬ (r = 0 ∨
          (Reentry.paths p).count ((Contacts.fromRoute v).cursor 44) = 0) := by tauto
      unfold routeShare blockThetaV2 Reentry.Th laneTheta
      dsimp only
      rw [if_pos hf, if_neg hr0, if_neg hcond1, if_neg hcond2, Reentry.coreSize k]
      have hU0_ne : Load.unitCap 0 ≠ 0 := hU0.ne'
      have hq_ne : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      rcases hk with h0 | h1
      · have hk0 : k = 0 := Fin.ext h0
        subst hk0
        have hw0 : Event.width 0 = 16 := by unfold Event.width; norm_num
        have ht0 : CellCommon.t16Of 0 = Moment.width := if_pos rfl
        rw [hw0, ht0]
        push_cast
        field_simp [hU0_ne, hq_ne]
        ring
      · have hk1 : k = 1 := Fin.ext h1
        subst hk1
        have hw1 : Event.width 1 = 32 := by unfold Event.width; norm_num
        have h10_val : ¬ ((1 : Fin 3).val = 0) := by norm_num
        have ht1 : CellCommon.t16Of 1 = (82 / 149) * Moment.width :=
          if_neg h10_val
        have hU1 : Load.unitCap 1 = (820 / 745) * Load.unitCap 0 := by
          rw [unitCap_rel (Or.inr rfl), if_neg h10_val]
        rw [hw1, ht1, hU1]
        push_cast
        field_simp [hU0_ne, hq_ne]
        ring
    · unfold routeShare blockThetaV2
      dsimp only
      rw [if_neg hf, if_pos (Or.inr hf), zero_mul, zero_div]

theorem atCore_eq_suffixMass_mul_guard (k : Fin 3) {q : ℕ}
    (a' : Batch.Bucket q) (z : Reentry.Core k) :
    let y := Reentry.drawAll k (Fin q) a'
    Reentry.atCore k a' z =
      suffixMass k y.1 (Reentry.coreWord k z) 0 y.2.1 *
        (Reentry.guardData (Reentry.routeOf k ∘ y.1)).g (Reentry.coreWord k z) y.2.2.2 := by
  dsimp only
  unfold Reentry.atCore suffixMass
  rw [Reentry.framesEq (Reentry.routeOf k ∘ (Reentry.drawAll k (Fin q) a').1)
    (Reentry.coreWord k z) (Reentry.drawAll k (Fin q) a').2.1]
  rfl

/-! ### Conditional Root-History Fiber Cardinality and Master `fee1` Upper Bound -/

/-- Set of helper core tuples `a : Fin q → Core k` whose root-hit set at `s₀` is `K`. -/
def coreSetFiber (k : Fin 3) (q : ℕ) (s₀ : Fin (Event.width k))
    (K : Finset (Fin q)) : Finset (Fin q → Reentry.Core k) :=
  Finset.univ.filter fun a =>
    (Finset.univ.filter fun h : Fin q => (a h).1 = s₀) = K

def coreTupleSplitEquiv (k : Fin 3) (q : ℕ) :
    (Fin q → Reentry.Core k) ≃
      (Fin q → Fin (Event.width k)) × (Fin q → Reentry.Bits 44) where
  toFun a := (fun h => (a h).1, fun h => (a h).2)
  invFun p h := (p.1 h, p.2 h)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev PackedTail (k : Fin 3) (q : ℕ) : Type :=
  Reentry.Strip (Fin q) × (Fin q → Event.Other k) × (Fin q → PhysicalRanks.Column)

private theorem card_bucketRest_eq_bits_mul_tail (k : Fin 3) (q : ℕ) :
    Fintype.card (BucketRest k q) =
      (2 ^ 44) ^ q * Fintype.card (PackedTail k q) := by
  unfold BucketRest PackedTail
  rw [Fintype.card_prod, Fintype.card_fun, Reentry.bitCount 44, Fintype.card_fin]

theorem coreSetFiber_card_eq (k : Fin 3) (q : ℕ) (s₀ : Fin (Event.width k))
    (K : Finset (Fin q)) :
    (coreSetFiber k q s₀ K).card =
      (Event.width k - 1) ^ (q - K.card) * (2 ^ 44) ^ q := by
  unfold coreSetFiber
  rw [Finset.card_eq_sum_ones, Finset.sum_filter,
    ← (coreTupleSplitEquiv k q).symm.sum_comp, Fintype.sum_prod_type]
  have hfst : ∀ (f : Fin q → Fin (Event.width k)) (bs : Fin q → Reentry.Bits 44),
      (Finset.univ.filter fun h : Fin q =>
        (((coreTupleSplitEquiv k q).symm (f, bs)) h).1 = s₀) =
      Finset.univ.filter (fun h : Fin q => f h = s₀) := by
    intro _ _
    rfl
  simp_rw [hfst]
  have hbs : ∀ f : Fin q → Fin (Event.width k),
      (∑ _ : Fin q → Reentry.Bits 44,
        if (Finset.univ.filter fun h : Fin q => f h = s₀) = K then (1 : ℕ) else 0) =
      (if (Finset.univ.filter fun h : Fin q => f h = s₀) = K then (1 : ℕ) else 0) *
        (2 ^ 44) ^ q := by
    intro f
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Reentry.bitCount 44,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm]
  simp_rw [hbs]
  rw [← Finset.sum_mul, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  let t (h : Fin q) : Finset (Fin (Event.width k)) :=
    if h ∈ K then {s₀} else Finset.univ \ {s₀}
  have hpi : Finset.univ.filter
      (fun f : Fin q → Fin (Event.width k) =>
        (Finset.univ.filter fun h : Fin q => f h = s₀) = K) =
      Fintype.piFinset t := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff, t]
    refine forall_congr' fun h => ?_
    by_cases hh : h ∈ K
    · rw [if_pos hh, Finset.mem_singleton]
      exact ⟨fun e => e.mpr hh, fun e => ⟨fun _ => hh, fun _ => e⟩⟩
    · rw [if_neg hh, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun e => ⟨Finset.mem_univ _, fun hs => hh (e.mp hs)⟩,
        fun e => ⟨fun hs => (e.2 hs).elim, fun hk => (hh hk).elim⟩⟩
  rw [hpi, Fintype.card_piFinset]
  have hcard : ∀ h : Fin q,
      (t h).card = if h ∈ Finset.univ \ K then Event.width k - 1 else 1 := by
    intro h
    by_cases hh : h ∈ K
    · have hnot : h ∉ Finset.univ \ K := by simp [hh]
      rw [if_neg hnot]
      dsimp only [t]
      rw [if_pos hh, Finset.card_singleton]
    · have hmem : h ∈ Finset.univ \ K := by simp [hh]
      rw [if_pos hmem]
      dsimp only [t]
      rw [if_neg hh,
        Finset.card_sdiff_of_subset (Finset.subset_univ ({s₀} : Finset (Fin (Event.width k)))),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  simp_rw [hcard]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ K),
    Finset.card_univ, Fintype.card_fin]

private theorem tail_card_mul_le {cO cC cS avgVal scoreVal : ℚ}
    (hO : 0 ≤ cO) (hC : 0 ≤ cC) (hS : 0 ≤ cS) (hle : avgVal ≤ scoreVal) :
    (cO * cC) * (cS * avgVal) ≤ (cS * (cO * cC)) * scoreVal := by
  calc
    (cO * cC) * (cS * avgVal) = ((cO * cC) * cS) * avgVal := by ring
    _ ≤ ((cO * cC) * cS) * scoreVal :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg hO hC) hS)
    _ = (cS * (cO * cC)) * scoreVal := by ring

private theorem sum_tail_le_suffixScoreAtV2 (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (z : Reentry.Core k) (r : ℕ) :
    (∑ tail : PackedTail k q,
      Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
        (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
          (Reentry.guardData (Reentry.routeOf k ∘ a)).g
            (Reentry.coreWord k z) tail.2.2)) ≤
    (Fintype.card (PackedTail k q) : ℚ) *
      (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ) := by
  let v := Reentry.coreWord k z
  let p := Reentry.routeOf k ∘ a
  let θ := blockThetaV2 k q a v 0 r
  have hnoS : Nonempty (Reentry.Strip (Fin q)) :=
    ⟨fun i _ => ⟨0, (Paths.limits i.val).1⟩⟩
  have hnoC : Nonempty (Fin q → PhysicalRanks.Column) := inferInstance
  have hcardS : (Fintype.card (Reentry.Strip (Fin q)) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcardC : (Fintype.card (Fin q → PhysicalRanks.Column) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [Fintype.sum_prod_type]
  dsimp only
  have hys : ∀ ys : Reentry.Strip (Fin q),
      (∑ rest2 : (Fin q → Event.Other k) × (Fin q → PhysicalRanks.Column),
        Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v rest2.2)) =
      ((Fintype.card (Fin q → Event.Other k) : ℚ) *
        (Fintype.card (Fin q → PhysicalRanks.Column) : ℚ)) *
        (Reentry.guardLaw (Fin q)).ev (fun yc =>
          Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc)) := by
    intro ys
    rw [Fintype.sum_prod_type]
    dsimp only
    have hyc :
        (∑ yc : Fin q → PhysicalRanks.Column,
          Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc)) =
        (Fintype.card (Fin q → PhysicalRanks.Column) : ℚ) *
          (Reentry.guardLaw (Fin q)).ev (fun yc =>
            Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc)) := by
      rw [Reentry.guardMean]
      unfold Reentry.avg
      rw [mul_div_cancel₀ _ hcardC]
    rw [Finset.sum_congr rfl fun _ _ => hyc,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [Finset.sum_congr rfl fun ys _ => hys ys, ← Finset.mul_sum]
  have havgS :
      (∑ ys : Reentry.Strip (Fin q),
        (Reentry.guardLaw (Fin q)).ev (fun yc =>
          Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc))) =
      (Fintype.card (Reentry.Strip (Fin q)) : ℚ) *
        Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
          (Reentry.guardLaw (Fin q)).ev (fun yc =>
            Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc))) := by
    unfold Reentry.avg
    rw [mul_div_cancel₀ _ hcardS]
  rw [havgS]
  have hle_max :
      Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
        (Reentry.guardLaw (Fin q)).ev (fun yc =>
          Moment.fee θ (suffixMass k a v 0 ys * (Reentry.guardData p).g v yc))) ≤
      (suffixScoreAtV2 k a v 0 r : ℚ) :=
    le_max_right 0 _
  have htail_card :
      (Fintype.card (PackedTail k q) : ℚ) =
        (Fintype.card (Reentry.Strip (Fin q)) : ℚ) *
          ((Fintype.card (Fin q → Event.Other k) : ℚ) *
            (Fintype.card (Fin q → PhysicalRanks.Column) : ℚ)) := by
    unfold PackedTail
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  rw [htail_card]
  exact tail_card_mul_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hle_max

private theorem sum_powerset_eq_choose_mul {q k' : ℕ} (hk' : k' ≤ q) (C : ℚ) :
    (∑ K : Finset (Fin q), if K.card = k' then C else 0) =
      (q.choose k' : ℚ) * C := by
  let g (m : ℕ) : ℚ := if m = k' then C else 0
  change (∑ K ∈ (Finset.univ : Finset (Finset (Fin q))), g K.card) = _
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  have hsmul : ∀ m : ℕ, q.choose m • g m = if m = k' then (q.choose m : ℚ) * C else 0 := by
    intro m
    dsimp only [g]
    rw [nsmul_eq_mul]
    by_cases hm : m = k'
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm, mul_zero]
  have hcongr : (∑ m ∈ Finset.range (q + 1), q.choose m • g m) =
      ∑ m ∈ Finset.range (q + 1), if m = k' then (q.choose m : ℚ) * C else 0 :=
    Finset.sum_congr rfl fun m _ => hsmul m
  rw [hcongr,
    Finset.sum_eq_single k' (fun m _ hne => if_neg hne)
      (fun hna => (hna (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))).elim),
    if_pos rfl]

private theorem siteRawScore_fee_le_sum_routes {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq : 0 < q) (hU0_pos : 0 < Load.unitCap 0)
    (hx_pos : 0 < Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ))
    {r : ℕ} (hθ : 0 ≤ Reentry.Th (CellCommon.t16Of k) r)
    (p : Fin (Event.width k) × Batch.Bucket q) :
    Moment.fee
      (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 *
        Reentry.Th (CellCommon.t16Of k) r)
      (Reentry.siteRawScore k p.1 p.2) ≤
    (Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)) *
      ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = p.1),
        Moment.fee
          (blockThetaV2 k q (Reentry.drawAll k (Fin q) p.2).1 (Reentry.coreWord k z) 0 r)
          (suffixMass k (Reentry.drawAll k (Fin q) p.2).1 (Reentry.coreWord k z) 0
            (Reentry.drawAll k (Fin q) p.2).2.1 *
            (Reentry.guardData (Reentry.routeOf k ∘ (Reentry.drawAll k (Fin q) p.2).1)).g
              (Reentry.coreWord k z) (Reentry.drawAll k (Fin q) p.2).2.2.2) := by
  let y := Reentry.drawAll k (Fin q) p.2
  let x : ℚ := Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)
  unfold Reentry.siteRawScore
  rw [sum_filter_core_fst k p.1 (Reentry.atCore k p.2)]
  have hshare_sum : (∑ b : Reentry.Bits 44, routeShare k y.1 (p.1, b)) ≤
      Reentry.prodSiteShare k y.1 p.1 := by
    rw [← sum_filter_core_fst k p.1 (routeShare k y.1)]
    exact sum_routeShare_le_prodSiteShare k y.1 p.1
  have hsub := fee_subsum_scaled hθ hx_pos
    (fun b : Reentry.Bits 44 => routeShare k y.1 (p.1, b))
    (fun b : Reentry.Bits 44 => Reentry.atCore k p.2 (p.1, b))
    (fun b => routeShare_nonneg k y.1 (p.1, b))
    (fun b => CellCommon.atCore_nonneg k p.2 (p.1, b))
    hshare_sum
  refine hsub.trans (le_of_eq ?_)
  rw [sum_filter_core_fst k p.1]
  refine congrArg (x * ·) (Finset.sum_congr rfl fun b _ => ?_)
  rw [routeShare_threshold_eq hk hq hU0_pos y.1 (p.1, b) r,
    atCore_eq_suffixMass_mul_guard k p.2 (p.1, b)]

private theorem sum_bucket_site_le_coreSetFiber (k : Fin 3) {q : ℕ} (k' r : ℕ)
    {x : ℚ} (hx0 : 0 ≤ x) (s₀ : Fin (Event.width k)) :
    (∑ a' : Batch.Bucket q,
      if Reentry.rootHits k s₀ a' = k' then
        x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
          Moment.fee
            (blockThetaV2 k q (Reentry.drawAll k (Fin q) a').1 (Reentry.coreWord k z) 0 r)
            (suffixMass k (Reentry.drawAll k (Fin q) a').1 (Reentry.coreWord k z) 0
              (Reentry.drawAll k (Fin q) a').2.1 *
              (Reentry.guardData (Reentry.routeOf k ∘ (Reentry.drawAll k (Fin q) a').1)).g
                (Reentry.coreWord k z) (Reentry.drawAll k (Fin q) a').2.2.2)
      else 0) ≤
    (x * (Fintype.card (PackedTail k q) : ℚ)) *
      ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
        ∑ K : Finset (Fin q),
          if K.card = k' then
            ∑ a ∈ coreSetFiber k q z.1 K,
              (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)
          else 0 := by
  let drawSymm := (Reentry.drawAll k (Fin q)).symm
  rw [← drawSymm.sum_comp, Fintype.sum_prod_type]
  have hdraw_step : ∀ a : Fin q → Reentry.Core k,
      (∑ tail : PackedTail k q,
        if Reentry.rootHits k s₀ (drawSymm (a, tail)) = k' then
          x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            Moment.fee
              (blockThetaV2 k q (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1
                (Reentry.coreWord k z) 0 r)
              (suffixMass k (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1
                (Reentry.coreWord k z) 0
                (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).2.1 *
                (Reentry.guardData
                  (Reentry.routeOf k ∘ (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1)).g
                  (Reentry.coreWord k z)
                  (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).2.2.2)
        else 0) ≤
      if (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card = k' then
        (x * (Fintype.card (PackedTail k q) : ℚ)) *
          ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)
      else 0 := by
    intro a
    have hrw : ∀ tail : PackedTail k q,
        Reentry.drawAll k (Fin q) (drawSymm (a, tail)) = (a, tail) :=
      fun tail => Equiv.apply_symm_apply _ (a, tail)
    have hhits : ∀ tail : PackedTail k q,
        Reentry.rootHits k s₀ (drawSymm (a, tail)) =
          (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card :=
      fun tail =>
        congrArg (fun pair : (Fin q → Reentry.Core k) × PackedTail k q =>
          (Finset.univ.filter fun h : Fin q => (pair.1 h).1 = s₀).card)
          (hrw tail)
    have hsummand : ∀ tail : PackedTail k q,
        (if Reentry.rootHits k s₀ (drawSymm (a, tail)) = k' then
          x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            Moment.fee
              (blockThetaV2 k q (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1
                (Reentry.coreWord k z) 0 r)
              (suffixMass k (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1
                (Reentry.coreWord k z) 0
                (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).2.1 *
                (Reentry.guardData
                  (Reentry.routeOf k ∘ (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).1)).g
                  (Reentry.coreWord k z)
                  (Reentry.drawAll k (Fin q) (drawSymm (a, tail))).2.2.2)
        else 0) =
        if (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card = k' then
          x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
              (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
                (Reentry.guardData (Reentry.routeOf k ∘ a)).g
                  (Reentry.coreWord k z) tail.2.2)
        else 0 := by
      intro tail
      rw [hhits tail, hrw tail]
    rw [Finset.sum_congr rfl fun tail _ => hsummand tail]
    by_cases hcard_eq :
        (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card = k'
    · have hlhs_pos :
          (∑ tail : PackedTail k q,
            if (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card = k' then
              x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
                Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
                  (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
                    (Reentry.guardData (Reentry.routeOf k ∘ a)).g
                      (Reentry.coreWord k z) tail.2.2)
            else 0) =
          ∑ tail : PackedTail k q,
            x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
              Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
                (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
                  (Reentry.guardData (Reentry.routeOf k ∘ a)).g
                    (Reentry.coreWord k z) tail.2.2) :=
        Finset.sum_congr rfl fun _ _ => if_pos hcard_eq
      rw [hlhs_pos, if_pos hcard_eq, ← Finset.mul_sum, Finset.sum_comm]
      have hsum_z :
          (∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            ∑ tail : PackedTail k q,
              Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
                (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
                  (Reentry.guardData (Reentry.routeOf k ∘ a)).g
                    (Reentry.coreWord k z) tail.2.2)) ≤
          ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
            (Fintype.card (PackedTail k q) : ℚ) *
              (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ) :=
        Finset.sum_le_sum fun z _ => sum_tail_le_suffixScoreAtV2 k a z r
      rw [← Finset.mul_sum] at hsum_z
      exact (mul_le_mul_of_nonneg_left hsum_z hx0).trans_eq (mul_assoc x _ _).symm
    · have hlhs_neg :
          (∑ tail : PackedTail k q,
            if (Finset.univ.filter fun h : Fin q => (a h).1 = s₀).card = k' then
              x * ∑ z ∈ Finset.univ.filter (fun z : Reentry.Core k => z.1 = s₀),
                Moment.fee (blockThetaV2 k q a (Reentry.coreWord k z) 0 r)
                  (suffixMass k a (Reentry.coreWord k z) 0 tail.1 *
                    (Reentry.guardData (Reentry.routeOf k ∘ a)).g
                      (Reentry.coreWord k z) tail.2.2)
            else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg hcard_eq
      rw [hlhs_neg, if_neg hcard_eq]
  refine (Finset.sum_le_sum fun a _ => hdraw_step a).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg ((x * (Fintype.card (PackedTail k q) : ℚ)) * ·)
    (Finset.sum_congr rfl fun z hz => ?_)
  have hzs : z.1 = s₀ := (Finset.mem_filter.mp hz).2
  rw [← hzs]
  rw [← Finset.sum_fiberwise
    (s := Finset.univ.filter fun a : Fin q → Reentry.Core k =>
      (Finset.univ.filter fun h : Fin q => (a h).1 = z.1).card = k')
    (g := fun a : Fin q → Reentry.Core k =>
      Finset.univ.filter fun h : Fin q => (a h).1 = z.1)]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hK : K.card = k'
  · rw [if_pos hK]
    have hfeq :
        (Finset.univ.filter fun a : Fin q → Reentry.Core k =>
          (Finset.univ.filter fun h : Fin q => (a h).1 = z.1).card = k').filter
          (fun a => (Finset.univ.filter fun h : Fin q => (a h).1 = z.1) = K) =
        coreSetFiber k q z.1 K := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coreSetFiber]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, hK], h⟩⟩
    rw [hfeq]
  · rw [if_neg hK]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := (Finset.mem_filter.mp ha).1
    have h2 := (Finset.mem_filter.mp ha).2
    have h3 := (Finset.mem_filter.mp h1).2
    rw [h2] at h3
    exact (hK h3).elim

private theorem rootHistory_card_algebra {u U cCore cTail ch pw b44 D : ℚ}
    (hu : u ≠ 0) (hc : cCore ≠ 0) :
    ((U / cCore) * cTail) * (cCore * (ch * ((pw * b44) * D))) =
      ((U / u) * D) * ((u * (ch * pw)) * (b44 * cTail)) := by
  field_simp [hu, hc]

/-- Equation (3) of the root-share reduction: any uniform bound `D ≥ 0` on the conditional
    root-history mean of `(suffixScoreAtV2 k a (coreWord k z) 0 r : ℚ)` bounds
    `fee1 (nuLawProd k q (j.val + 1)) (ZProd k q) (Th (t16Of k) r)` by
    `(Load.unitCap k / Event.width k) * D`. -/
theorem fee1_nuLawProd_le_rootHistoryBound {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (j : Fin q) (r : ℕ) {D : ℚ} (_hD0 : 0 ≤ D)
    (hD : ∀ (z : Reentry.Core k) (K : Finset (Fin q)),
      K.card = j.val + 1 →
      (∑ a ∈ coreSetFiber k q z.1 K,
        (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
      ((coreSetFiber k q z.1 K).card : ℚ) * D) :
    Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    (Load.unitCap k / (Event.width k : ℚ)) * D := by
  let θ := Reentry.Th (CellCommon.t16Of k) r
  have hθ : 0 ≤ θ := by
    unfold θ Reentry.Th
    split_ifs
    · exact le_rfl
    · exact div_nonneg
        (mul_nonneg (CellCommon.ht16Of k).le (pow_nonneg (by norm_num) _))
        (by norm_num)
  rw [fee1_nuLawProd_eq k j hθ]
  rcases (Load.capPos 0).eq_or_lt with hU0_zero | hU0_pos
  · have hUk0 : Load.unitCap k = 0 := by
      rw [unitCap_rel hk, ← hU0_zero, mul_zero]
    have hsum0 :
        (∑ p ∈ Reentry.rootFiber k q (j.val + 1),
          Moment.fee (Reentry.prodSiteShare k (Reentry.drawAll k (Fin q) p.2).1 p.1 * θ)
            (Reentry.siteRawScore k p.1 p.2)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hX0 : Reentry.siteRawScore k p.1 p.2 = 0 := by
        unfold Reentry.siteRawScore
        rw [hUk0, zero_div, zero_mul]
      rw [hX0, Draw2754P.FeeShare.fee_at_zero
        (mul_nonneg (prodSiteShare_nonneg_root k _ p.1) hθ)]
    rw [hsum0, hUk0, zero_div, zero_div, zero_mul]
  · have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
    have hUk_pos : 0 < Load.unitCap k := by
      rw [unitCap_rel hk]
      refine mul_pos ?_ hU0_pos
      split_ifs <;> norm_num
    have hw_pos : 0 < Event.width k := (Event.limits k).1
    have hCore_pos : (0 : ℚ) < (Fintype.card (Reentry.Core k) : ℚ) := by
      rw [Reentry.coreSize k]
      exact_mod_cast Nat.mul_pos hw_pos (Nat.two_pow_pos 44)
    let x : ℚ := Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)
    have hx_pos : 0 < x := div_pos hUk_pos hCore_pos
    have hF_pos : (0 : ℚ) < ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) :=
      Nat.cast_pos.mpr (rootFiber_card_pos k j)
    have hF_cast : ((Reentry.rootFiber k q (j.val + 1)).card : ℚ) =
        ((Event.width k : ℚ) *
          ((q.choose (j.val + 1) : ℚ) *
            (((Event.width k - 1) ^ (q - (j.val + 1)) : ℕ) : ℚ))) *
          ((((2 ^ 44) ^ q : ℕ) : ℚ) * (Fintype.card (PackedTail k q) : ℚ)) := by
      rw [rootFiber_card_eq k (Nat.succ_le_of_lt j.isLt),
        card_bucketRest_eq_bits_mul_tail k q,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [div_le_iff₀ hF_pos, hF_cast]
    refine (Finset.sum_le_sum fun p _ =>
      siteRawScore_fee_le_sum_routes hk hq hU0_pos hx_pos hθ p).trans ?_
    unfold Reentry.rootFiber
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun s₀ _ =>
      sum_bucket_site_le_coreSetFiber k (j.val + 1) r hx_pos.le s₀).trans ?_
    rw [← Finset.mul_sum,
      Finset.sum_fiberwise (s := Finset.univ) (g := fun z : Reentry.Core k => z.1)]
    let cardCF : ℕ := (Event.width k - 1) ^ (q - (j.val + 1)) * (2 ^ 44) ^ q
    have hper_z : ∀ z : Reentry.Core k,
        (∑ K : Finset (Fin q),
          if K.card = j.val + 1 then
            ∑ a ∈ coreSetFiber k q z.1 K,
              (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)
          else 0) ≤
        (q.choose (j.val + 1) : ℚ) * ((cardCF : ℚ) * D) := by
      intro z
      have hK_le : ∀ K : Finset (Fin q),
          (if K.card = j.val + 1 then
            ∑ a ∈ coreSetFiber k q z.1 K,
              (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)
          else 0) ≤
          if K.card = j.val + 1 then (cardCF : ℚ) * D else 0 := by
        intro K
        by_cases hK : K.card = j.val + 1
        · rw [if_pos hK, if_pos hK]
          have hd := hD z K hK
          rw [coreSetFiber_card_eq, hK] at hd
          exact hd
        · rw [if_neg hK, if_neg hK]
      refine (Finset.sum_le_sum fun K _ => hK_le K).trans (le_of_eq ?_)
      exact sum_powerset_eq_choose_mul (Nat.succ_le_of_lt j.isLt) ((cardCF : ℚ) * D)
    have hsum_z_le :
        (∑ z : Reentry.Core k,
          ∑ K : Finset (Fin q),
            if K.card = j.val + 1 then
              ∑ a ∈ coreSetFiber k q z.1 K,
                (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)
            else 0) ≤
        (Fintype.card (Reentry.Core k) : ℚ) *
          ((q.choose (j.val + 1) : ℚ) * ((cardCF : ℚ) * D)) := by
      refine (Finset.sum_le_sum fun z _ => hper_z z).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcoef_nn : (0 : ℚ) ≤ x * (Fintype.card (PackedTail k q) : ℚ) :=
      mul_nonneg hx_pos.le (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum_z_le hcoef_nn).trans (le_of_eq ?_)
    have hw_ne : (Event.width k : ℚ) ≠ 0 := (Nat.cast_pos.mpr hw_pos).ne'
    have hcardCF_cast : (cardCF : ℚ) =
        (((Event.width k - 1) ^ (q - (j.val + 1)) : ℕ) : ℚ) *
          (((2 ^ 44) ^ q : ℕ) : ℚ) := by
      dsimp only [cardCF]
      exact Nat.cast_mul _ _
    rw [hcardCF_cast]
    exact rootHistory_card_algebra hw_ne hCore_pos.ne'

/-! ### Specializations to `rootCost` (`j.val < 8`) and `ScalarRootBound` (`¬ (j.val < 8)`) -/

/-- Reduction of `rootCost` for `(nuLawProd, ZProd)` against `CstPhysV2` to the conditional
    root-history bound `E[suffixScoreAtV2] ≤ (39/40)^(q - k₀) * CstPhysV2 0 (rsRoot j) r / 2^172`. -/
theorem rootCost_of_stepBound {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (Oe : ExactOffers) (j : Fin q) (r : ℕ)
    (hCst0 : 0 ≤ CstPhysV2 k q Oe 0 (CellCommon.rsRoot j) r)
    (hstep : ∀ (z : Reentry.Core k) (K : Finset (Fin q)),
      K.card = j.val + 1 →
      (∑ a ∈ coreSetFiber k q z.1 K,
        (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
      ((coreSetFiber k q z.1 K).card : ℚ) *
        (CstPhysV2 k q Oe 0 (CellCommon.rsRoot j) r /
          (rho ^ (q - (j.val + 1)) * (2 : ℚ) ^ 172))) :
    Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) q j *
      CstPhysV2 k q Oe 0 (CellCommon.rsRoot j) r) := by
  have hrho : (0 : ℚ) ≤ rho := by unfold rho; norm_num
  have hD0 : 0 ≤ CstPhysV2 k q Oe 0 (CellCommon.rsRoot j) r /
      (rho ^ (q - (j.val + 1)) * (2 : ℚ) ^ 172) :=
    div_nonneg hCst0 (mul_nonneg (pow_nonneg hrho _) (by norm_num))
  refine (fee1_nuLawProd_le_rootHistoryBound hk j r hD0 hstep).trans (le_of_eq ?_)
  unfold CellCommon.scRoot
  ring

theorem suffixScoreAtV2_zero_lane_eq (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) :
    (suffixScoreAtV2 k a v 0 0 : ℚ) =
      Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
        suffixMass k a v 0 ys *
          (Reentry.guardLaw (Fin q)).ev
            ((Reentry.guardData (Reentry.routeOf k ∘ a)).g v)) := by
  let p := Reentry.routeOf k ∘ a
  have hth : blockThetaV2 k q a v 0 0 = 0 := by
    unfold blockThetaV2
    exact if_pos (Or.inl rfl)
  have hinner : ∀ ys : Reentry.Strip (Fin q),
      (Reentry.guardLaw (Fin q)).ev (fun c =>
        Moment.fee (blockThetaV2 k q a v 0 0)
          (suffixMass k a v 0 ys * (Reentry.guardData p).g v c)) =
      suffixMass k a v 0 ys * (Reentry.guardLaw (Fin q)).ev ((Reentry.guardData p).g v) := by
    intro ys
    rw [hth]
    unfold Short2755.Primary.RateAudit.Law.ev
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    have hnn : 0 ≤ suffixMass k a v 0 ys * (Reentry.guardData p).g v c :=
      mul_nonneg (Lanes.massPos _) ((Reentry.guardData p).obs v c)
    rw [Draw2754P.DiagLemmas.fee_zero hnn]
    ring
  have hcoe : (suffixScoreAtV2 k a v 0 0 : ℚ) =
      max 0 (Reentry.avg fun ys : Reentry.Strip (Fin q) =>
        (Reentry.guardLaw (Fin q)).ev fun c =>
          Moment.fee (blockThetaV2 k q a v 0 0)
            (suffixMass k a v 0 ys * (Reentry.guardData p).g v c)) := rfl
  rw [hcoe, congrArg Reentry.avg (funext hinner)]
  refine max_eq_right ?_
  unfold Reentry.avg
  refine div_nonneg (Finset.sum_nonneg fun ys _ => ?_) (Nat.cast_nonneg _)
  exact mul_nonneg (Lanes.massPos _)
    (Finset.sum_nonneg fun c _ =>
      mul_nonneg ((Reentry.guardLaw (Fin q)).pos c) ((Reentry.guardData p).obs v c))

/-- Reduction of `CellCommon.ScalarRootBound` for `(nuLawProd, ZProd)` on `q ≥ 9` cells to the
    conditional root-history linear bound `E[linearScore] ≤ scalar0 (j.val + 1) / 2^244`. -/
theorem scalarRootBound_of_linearBound {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (V : ChainDetailed.Page) (scalar0 : ℕ → ℕ)
    (hlin : ∀ (j : Fin q), ¬ (j.val < 8) →
      ∀ (z : Reentry.Core k) (K : Finset (Fin q)),
        K.card = j.val + 1 →
        (∑ a ∈ coreSetFiber k q z.1 K,
          Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
            suffixMass k a (Reentry.coreWord k z) 0 ys *
              (Reentry.guardLaw (Fin q)).ev
                ((Reentry.guardData (Reentry.routeOf k ∘ a)).g
                  (Reentry.coreWord k z)))) ≤
        ((coreSetFiber k q z.1 K).card : ℚ) *
          ((scalar0 (j.val + 1) : ℚ) / (2 : ℚ) ^ 244)) :
    CellCommon.ScalarRootBound k
      (fun j => nuLawProd k q (j.val + 1))
      (fun _ => Reentry.ZProd k q)
      (CellCommon.LRootGe9 (Event.width k) q V scalar0) := by
  intro j hj8
  have hev : (nuLawProd k q (j.val + 1)).ev (Reentry.ZProd k q) =
      Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
        (Reentry.Th (CellCommon.t16Of k) 0) := by
    have hth0 : Reentry.Th (CellCommon.t16Of k) 0 = 0 := if_pos rfl
    rw [hth0]
    unfold Reentry.fee1 Short2755.Primary.RateAudit.Law.ev
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Draw2754P.DiagLemmas.fee_zero (ZProd_nonneg_root k q c)]
  rw [hev]
  have hD0 : 0 ≤ (scalar0 (j.val + 1) : ℚ) / (2 : ℚ) ^ 244 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hbound := fee1_nuLawProd_le_rootHistoryBound hk j 0 hD0 (fun z K hK => by
    rw [Finset.sum_congr rfl fun a _ =>
      suffixScoreAtV2_zero_lane_eq k a (Reentry.coreWord k z)]
    exact hlin j hj8 z K hK)
  refine hbound.trans (le_of_eq ?_)
  unfold CellCommon.LRootGe9
  rw [if_neg hj8]
  ring

end
end Uniform2754.ChainDetailed.Product
