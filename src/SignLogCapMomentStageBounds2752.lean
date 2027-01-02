import SignLogCapMomentStages2752

/-! # `CERT.3.2.6` Numeric Stage Bounds: `hhard`, `hbad`, `hfail`, and `hstop`

Discharges the numeric/combinatorial parts of `hhard` (all 4 stages), `hbad` (all 4 stages),
`hfail` (all 4 stages), and `hstop` directly from existing verified tables
(`Uniform2752.SignSheet15.{wholeCacheSlack_ok, stage_surcharge_ok, pow_le_powerQ}`,
`FSOwnerPrefix2752.md`, and `quotes15`):
* **§1 (`hhard`, 4 stages)**:
  - `owner_whole_cache_hard_le` and `owner_first_list_hard_le` from `wholeCacheSlack_ok`
    (width `16/32/64`: `fixed + 97 + slots + bank/menu + 1150000 ≤ widthBlocks + 1250000`).
  - `ht0_hard_budget_le` (`570411 + 192352 + 1100000 = 1862763 ≤ 1870411`),
    `ht1_hard_budget_le` (`917683 + 203040 + 1090041 = 2210764 ≤ 2210765`),
    `ht2_hard_budget_le` (`570411 + 202128 + 1328199 = 2100738 ≤ 2100739`).
* **§2 (`hbad`, 4 stages)**:
  - `stage_bad_sum_le` (0 premises): proves
    `(stageLoss s + stageBucketQ s + stageVetoQ s + (1 - stageHitQ s)^offers : ℝ) ≤ stageBadQ s`
    for every `s : Fin 4` directly from `stage_surcharge_ok` and `pow_le_powerQ`.
  - `hbad_of_four_defects`: 4-event union bound discharging `hbad` on any fiber `E`.
* **§3 (`hfail`, 4 stages)**:
  - `stage_fail01_sum_le` (0 premises): proves
    `(stageLoss s + stageBucketQ s + stageVetoQ s + (1 - stageHitQ s)^stageLimit s + stageBadQ s / 8192 : ℝ) ≤ stageFailQ s`
    for `s ∈ {0, 1}`.
  - `stage_fail23_sum_le` (0 premises): proves
    `(stageLoss s + stageBucketQ s + stageVetoQ s + (1 - stageHitQ s)^offers + stageVetoQ s : ℝ) ≤ stageBadQ s + stageVetoQ s`
    for `s ∈ {2, 3}`.
  - `hfail_01_of_five_defects` and `hfail_23_of_five_defects`: 5-event union bounds discharging
    `hfail` for all 4 stages.
* **§4 (`hstop`, 0 numeric premises)**:
  - `nextVal_ge_one`, `nextVal_eq_val_succ`, `elim_value_le_nextVal` (0 premises): proves
    `o.elim 1 sheet15Flow.value ≤ nextValAt quotes15 j` whenever `o = none ∨ o = some ⟨j+1, _⟩`.
  - `hstop_of_collapsed_times`: discharges all five conjuncts of `hfresh_w_concrete`'s `hstop`
    from stage-time collapse on failure and `≤ 154` terminal tail on owner success.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Digest (Mark History Place)
open Uniform2752.SignSheet15
  (widthBlocks wholeCacheSpec slotSum wholeCacheSlack_ok
   stageLimit stageLoss stageHitNum stageHitDen stageHitQ
   stageBucketQ stageVetoQ stageBadQ stageBaseQ stageFailQ
   powerQ pow_le_powerQ stage_surcharge_ok quotes15 nextValAt)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. `hhard` for all 4 stages (`wholeCacheSlack_ok` + `FSOwnerPrefix2752.md`) -/

/-- Owner whole-cache hard block bound (`CERT.3.2.6.1`, 0 extra numeric premises):
any owner execution bounded by `fixed + 97 + slots + bank + offers` (with `bank ≤ 65536`,
`offers ≤ 1150000`) fits inside `widthBlocks (widthIndex w) + 1250000`. -/
theorem owner_whole_cache_hard_le (w : Width)
    {cost fixed slots bank offers : ℕ}
    (hsum : cost ≤ fixed + 97 + slots + bank + offers)
    (hfixed : fixed ≤ ownerFixedBlocks w)
    (hslots : slots ≤ slotSum 0 (wholeCacheSpec (widthIndex w)).2.2.1)
    (hbank : bank ≤ 65536)
    (hoffers : offers ≤ 1150000) :
    cost ≤ widthBlocks (widthIndex w) + 1250000 := by
  have hslack := wholeCacheSlack_ok (widthIndex w)
  have hfixed_eq : (wholeCacheSpec (widthIndex w)).2.2.2.1 = ownerFixedBlocks w := by
    cases w <;> rfl
  rcases hslack with ⟨hbank_eq, _, hunif, _⟩
  dsimp only at hbank_eq hunif
  rw [hfixed_eq, hbank_eq] at hunif
  omega

/-- Owner first-list hard block bound (`CERT.3.2.6.1`, 0 extra numeric premises):
any owner execution bounded by `fixed + 97 + slots + menu + offers` (with `menu = 8*w*(2*k+20)`,
`offers ≤ 1150000`) fits inside `widthBlocks (widthIndex w) + 1250000`. -/
theorem owner_first_list_hard_le (w : Width)
    {cost fixed slots menu offers : ℕ}
    (hsum : cost ≤ fixed + 97 + slots + menu + offers)
    (hfixed : fixed ≤ ownerFixedBlocks w)
    (hslots : slots ≤ slotSum 0 (wholeCacheSpec (widthIndex w)).2.2.1)
    (hmenu : menu ≤ 8 * (wholeCacheSpec (widthIndex w)).1 *
      (2 * (wholeCacheSpec (widthIndex w)).2.1 + 20))
    (hoffers : offers ≤ 1150000) :
    cost ≤ widthBlocks (widthIndex w) + 1250000 := by
  have hslack := wholeCacheSlack_ok (widthIndex w)
  have hfixed_eq : (wholeCacheSpec (widthIndex w)).2.2.2.1 = ownerFixedBlocks w := by
    cases w <;> rfl
  rcases hslack with ⟨_, hfirst, _, _⟩
  dsimp only at hfirst
  rw [hfixed_eq] at hfirst
  omega

/-- HT0 hard block bound (`CERT.3.2.6.2`, `FSOwnerPrefix2752.md`):
`setup ≤ 570411`, `tree ≤ 192352`, `offers ≤ 1100000` implies `cost ≤ 1862763 ≤ 1870411`. -/
theorem ht0_hard_budget_le {cost setup treeCost offers : ℕ}
    (hsum : cost ≤ setup + treeCost + offers)
    (hsetup : setup ≤ 570411) (htree : treeCost ≤ 192352) (hoffers : offers ≤ 1100000) :
    cost ≤ 1870411 := by
  omega

/-- HT1 hard block bound (`CERT.3.2.6.3`, `FSOwnerPrefix2752.md`):
`setup ≤ 917683`, `tree ≤ 203040`, `offers ≤ 1090041` implies `cost ≤ 2210764 ≤ 2210765`. -/
theorem ht1_hard_budget_le {cost setup treeCost offers : ℕ}
    (hsum : cost ≤ setup + treeCost + offers)
    (hsetup : setup ≤ 917683) (htree : treeCost ≤ 203040) (hoffers : offers ≤ 1090041) :
    cost ≤ 2210765 := by
  omega

/-- HT2 hard block bound (`CERT.3.2.6.4`, `FSOwnerPrefix2752.md`):
`setup ≤ 570411`, `tree ≤ 202128`, `offers ≤ 1328199` implies `cost ≤ 2100738 ≤ 2100739`. -/
theorem ht2_hard_budget_le {cost setup treeCost offers : ℕ}
    (hsum : cost ≤ setup + treeCost + offers)
    (hsetup : setup ≤ 570411) (htree : treeCost ≤ 202128) (hoffers : offers ≤ 1328199) :
    cost ≤ 2100739 := by
  omega

/-! ## 2. `hbad` for all 4 stages (`stage_surcharge_ok` + `pow_le_powerQ`) -/

private theorem one_sub_stageHitQ_eq (s : Fin 4) :
    1 - stageHitQ s = ((stageHitDen - stageHitNum s : ℕ) : ℚ) / (stageHitDen : ℚ) := by
  have hlt : stageHitNum s < stageHitDen := (stage_surcharge_ok s).2.2.2.2.1
  unfold stageHitQ
  have hden : (stageHitDen : ℚ) ≠ 0 := by unfold stageHitDen; positivity
  rw [Nat.cast_sub hlt.le, sub_div, div_self hden]

private theorem one_sub_stageHitQ_pow_le (s : Fin 4) {n : ℕ} (hn : n < 2 ^ 33) :
    (1 - stageHitQ s) ^ n ≤ powerQ (stageHitDen - stageHitNum s) stageHitDen n := by
  rw [one_sub_stageHitQ_eq s]
  exact pow_le_powerQ (by unfold stageHitDen; positivity) hn

/-- **0-premise numeric `hbad` budget**: for all 4 stages `s : Fin 4`,
`stageLoss s + stageBucketQ s + stageVetoQ s + (1 - stageHitQ s)^offers ≤ stageBadQ s`. -/
theorem stage_bad_sum_le (s : Fin 4) :
    (stageLoss s : ℝ) + (stageBucketQ s : ℝ) + (stageVetoQ s : ℝ) +
      (1 - (stageHitQ s : ℝ)) ^ (Uniform2752.CountScreen.data s.val).offers ≤
    (stageBadQ s : ℝ) := by
  have hoff_lt : (Uniform2752.CountScreen.data s.val).offers < 2 ^ 33 := by
    fin_cases s <;> decide
  have hpow : (1 - stageHitQ s) ^ (Uniform2752.CountScreen.data s.val).offers ≤
      powerQ (stageHitDen - stageHitNum s) stageHitDen (Uniform2752.CountScreen.data s.val).offers :=
    one_sub_stageHitQ_pow_le s hoff_lt
  have hok := (stage_surcharge_ok s).2.2.2.2.2.2.2.1
  have hq : stageLoss s + stageBucketQ s + stageVetoQ s +
      (1 - stageHitQ s) ^ (Uniform2752.CountScreen.data s.val).offers ≤ stageBadQ s := by
    unfold stageBaseQ at hok
    linarith
  exact_mod_cast hq

/-- 4-event union bound discharging `hbad` (`Pr[E ∧ succ ∧ ¬ Good] ≤ stageBadQ s * Pr[E]`)
for any stage `s : Fin 4` from the four defect probability bounds (`loss`, `bucket`, `veto`,
`oldMiss`). -/
theorem hbad_of_four_defects {X : Type} [Fintype X] (s : Fin 4)
    (E succ Good D_loss D_bkt D_veto D_miss : X → Prop)
    (hcover : ∀ x, E x → succ x → ¬ Good x → D_loss x ∨ D_bkt x ∨ D_veto x ∨ D_miss x)
    (hloss : (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) ≤
      (stageLoss s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hbkt : (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) ≤
      (stageBucketQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hveto : (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) ≤
      (stageVetoQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hmiss : (𝔼 x : X, if E x ∧ D_miss x then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ s : ℝ)) ^ (Uniform2752.CountScreen.data s.val).offers *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then (1 : ℝ) else 0) ≤
    (stageBadQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have hprob0 : 0 ≤ 𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hunion :
      (𝔼 x : X, if E x ∧ succ x ∧ ¬ Good x then (1 : ℝ) else 0) ≤
      (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_miss x then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : E x ∧ succ x ∧ ¬ Good x
    · simp only [if_pos h]
      rcases hcover x h.1 h.2.1 h.2.2 with h1 | h2 | h3 | h4
      · simp [h.1, h1]; positivity
      · simp [h.1, h2]; positivity
      · simp [h.1, h3]; positivity
      · simp [h.1, h4]; positivity
    · simp only [if_neg h]
      positivity
  have hsum := hunion.trans (add_le_add (add_le_add (add_le_add hloss hbkt) hveto) hmiss)
  have hcoef :
      ((stageLoss s : ℝ) + (stageBucketQ s : ℝ) + (stageVetoQ s : ℝ) +
        (1 - (stageHitQ s : ℝ)) ^ (Uniform2752.CountScreen.data s.val).offers) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0) ≤
      (stageBadQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_right (stage_bad_sum_le s) hprob0
  linarith

/-! ## 3. `hfail` for all 4 stages (`stage_surcharge_ok` + `pow_le_powerQ`) -/

/-- **0-premise numeric `hfail` budget for stages 0 & 1 (Owner, HT0)**. -/
theorem stage_fail01_sum_le (s : Fin 4) (hs : s.val < 2) :
    (stageLoss s : ℝ) + (stageBucketQ s : ℝ) + (stageVetoQ s : ℝ) +
      (1 - (stageHitQ s : ℝ)) ^ stageLimit s + (stageBadQ s : ℝ) / 8192 ≤
    (stageFailQ s : ℝ) := by
  have hlim_lt : stageLimit s < 2 ^ 33 := by fin_cases s <;> decide
  have hpow := one_sub_stageHitQ_pow_le s hlim_lt
  have hq : stageLoss s + stageBucketQ s + stageVetoQ s +
      (1 - stageHitQ s) ^ stageLimit s + stageBadQ s / 8192 ≤ stageFailQ s := by
    unfold stageFailQ stageBaseQ
    rw [if_pos hs]
    linarith
  exact_mod_cast hq

/-- **0-premise numeric `hfail` budget for stages 2 & 3 (HT1, HT2)**. -/
theorem stage_fail23_sum_le (s : Fin 4) :
    (stageLoss s : ℝ) + (stageBucketQ s : ℝ) + (stageVetoQ s : ℝ) +
      (1 - (stageHitQ s : ℝ)) ^ (Uniform2752.CountScreen.data s.val).offers +
      (stageVetoQ s : ℝ) ≤
    ((stageBadQ s + stageVetoQ s : ℚ) : ℝ) := by
  have h := stage_bad_sum_le s
  push_cast
  linarith

/-- 5-event union bound discharging `hfail` for stages `s ∈ {0, 1}` (Owner, HT0). -/
theorem hfail_01_of_five_defects {X : Type} [Fintype X] (s : Fin 4) (hs : s.val < 2)
    (E succ D_loss D_bkt D_veto D_newMiss D_extra : X → Prop)
    (hcover : ∀ x, E x → ¬ succ x → D_loss x ∨ D_bkt x ∨ D_veto x ∨ D_newMiss x ∨ D_extra x)
    (hloss : (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) ≤
      (stageLoss s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hbkt : (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) ≤
      (stageBucketQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hveto : (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) ≤
      (stageVetoQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hnew : (𝔼 x : X, if E x ∧ D_newMiss x then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ s : ℝ)) ^ stageLimit s * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hextra : (𝔼 x : X, if E x ∧ D_extra x then (1 : ℝ) else 0) ≤
      ((stageBadQ s : ℝ) / 8192) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) ≤
    (stageFailQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have hprob0 : 0 ≤ 𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hunion :
      (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) ≤
      (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_newMiss x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_extra x then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib,
      ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : E x ∧ ¬ succ x
    · simp only [if_pos h]
      rcases hcover x h.1 h.2 with h1 | h2 | h3 | h4 | h5
      · simp [h.1, h1]; positivity
      · simp [h.1, h2]; positivity
      · simp [h.1, h3]; positivity
      · simp [h.1, h4]; positivity
      · simp [h.1, h5]; positivity
    · simp only [if_neg h]
      positivity
  have hsum := hunion.trans
    (add_le_add (add_le_add (add_le_add (add_le_add hloss hbkt) hveto) hnew) hextra)
  have hcoef := mul_le_mul_of_nonneg_right (stage_fail01_sum_le s hs) hprob0
  linarith

/-- 5-event union bound discharging `hfail` for stages `s ∈ {2, 3}` (HT1, HT2). -/
theorem hfail_23_of_five_defects {X : Type} [Fintype X] (s : Fin 4)
    (E succ D_loss D_bkt D_veto D_miss D_refusal : X → Prop)
    (hcover : ∀ x, E x → ¬ succ x → D_loss x ∨ D_bkt x ∨ D_veto x ∨ D_miss x ∨ D_refusal x)
    (hloss : (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) ≤
      (stageLoss s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hbkt : (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) ≤
      (stageBucketQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hveto : (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) ≤
      (stageVetoQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hmiss : (𝔼 x : X, if E x ∧ D_miss x then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ s : ℝ)) ^ (Uniform2752.CountScreen.data s.val).offers *
        (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (href : (𝔼 x : X, if E x ∧ D_refusal x then (1 : ℝ) else 0) ≤
      (stageVetoQ s : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) ≤
    ((stageBadQ s + stageVetoQ s : ℚ) : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
  have hprob0 : 0 ≤ 𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hunion :
      (𝔼 x : X, if E x ∧ ¬ succ x then (1 : ℝ) else 0) ≤
      (𝔼 x : X, if E x ∧ D_loss x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_bkt x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_veto x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_miss x then (1 : ℝ) else 0) +
      (𝔼 x : X, if E x ∧ D_refusal x then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib,
      ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : E x ∧ ¬ succ x
    · simp only [if_pos h]
      rcases hcover x h.1 h.2 with h1 | h2 | h3 | h4 | h5
      · simp [h.1, h1]; positivity
      · simp [h.1, h2]; positivity
      · simp [h.1, h3]; positivity
      · simp [h.1, h4]; positivity
      · simp [h.1, h5]; positivity
    · simp only [if_neg h]
      positivity
  have hsum := hunion.trans
    (add_le_add (add_le_add (add_le_add (add_le_add hloss hbkt) hveto) hmiss) href)
  have hcoef := mul_le_mul_of_nonneg_right (stage_fail23_sum_le s) hprob0
  linarith

/-! ## 4. `hstop` kinematics and `nextValAt quotes15` bounds (0 numeric premises) -/

theorem nextVal_ge_one (j : Level) : (1 : ℝ) ≤ (nextValAt quotes15 j : ℝ) := by
  have hq : ∀ l : Fin 15, (1 : ℚ) ≤ nextValAt quotes15 l := by decide +kernel
  exact_mod_cast hq j

theorem nextVal_eq_val_succ (j : Level) (hj : j.val + 1 < 15) :
    (nextValAt quotes15 j : ℝ) = sheet15Flow.value ⟨j.val + 1, hj⟩ := by
  change (nextValAt quotes15 j : ℝ) =
    (Uniform2752.SignSheet15.valAt quotes15 ⟨j.val + 1, hj⟩ : ℝ)
  unfold nextValAt Uniform2752.SignSheet15.valAt
  rw [dif_pos hj]

/-- **0-premise `hstop` quote bound**: whenever `o` is either `none` (stopped/level 14) or
`some ⟨j + 1, hj⟩` (payment count advanced by 1), `o.elim 1 sheet15Flow.value ≤ nextValAt quotes15 j`. -/
theorem elim_value_le_nextVal (j : Level) (o : Option Level)
    (ho : o = none ∨ ∃ hj : j.val + 1 < 15, o = some ⟨j.val + 1, hj⟩) :
    o.elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ) := by
  rcases ho with rfl | ⟨hj, rfl⟩
  · simpa using nextVal_ge_one j
  · simp [nextVal_eq_val_succ j hj]

/-- Discharges all five conjuncts of `hfresh_w_concrete`'s `hstop` from stage-time collapse
on failure, next-level advancement (`none` or `j + 1`), and `≤ 154` terminal tail on owner
success. -/
theorem hstop_of_collapsed_times {D : Finset Query}
    (s : Submission) (sk : SecretKey) (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (m : Message) {i : ℕ} {j : Level} (st : StageTimes D)
    (succ3 succ2 succ1 succ0 : (D → BitVec 256) → Prop) (g : D → BitVec 256)
    (hf3 : ¬ succ3 g →
      st.tHT1 g = st.tHT2 g ∧ st.tHT0 g = st.tHT2 g ∧ st.tOwn g = st.tHT2 g ∧
      feeAt s sk tree mark (i + 1) (m, g) ≤ runBlocks s sk (m, g) (st.tOwn g).val ∧
      (liveAt s sk tree mark (i + 1) (m, g) = none ∨
        ∃ hj : j.val + 1 < 15, liveAt s sk tree mark (i + 1) (m, g) = some ⟨j.val + 1, hj⟩))
    (hf2 : succ3 g → ¬ succ2 g →
      st.tHT0 g = st.tHT1 g ∧ st.tOwn g = st.tHT1 g ∧
      feeAt s sk tree mark (i + 1) (m, g) ≤ runBlocks s sk (m, g) (st.tOwn g).val ∧
      (liveAt s sk tree mark (i + 1) (m, g) = none ∨
        ∃ hj : j.val + 1 < 15, liveAt s sk tree mark (i + 1) (m, g) = some ⟨j.val + 1, hj⟩))
    (hf1 : succ3 g → succ2 g → ¬ succ1 g →
      st.tOwn g = st.tHT0 g ∧
      feeAt s sk tree mark (i + 1) (m, g) ≤ runBlocks s sk (m, g) (st.tOwn g).val ∧
      (liveAt s sk tree mark (i + 1) (m, g) = none ∨
        ∃ hj : j.val + 1 < 15, liveAt s sk tree mark (i + 1) (m, g) = some ⟨j.val + 1, hj⟩))
    (hf0 : succ3 g → succ2 g → succ1 g → ¬ succ0 g →
      feeAt s sk tree mark (i + 1) (m, g) ≤ runBlocks s sk (m, g) (st.tOwn g).val ∧
      (liveAt s sk tree mark (i + 1) (m, g) = none ∨
        ∃ hj : j.val + 1 < 15, liveAt s sk tree mark (i + 1) (m, g) = some ⟨j.val + 1, hj⟩))
    (hs0 : succ3 g → succ2 g → succ1 g → succ0 g →
      feeAt s sk tree mark (i + 1) (m, g) ≤ runBlocks s sk (m, g) (st.tOwn g).val + 154 ∧
      liveAt s sk tree mark (i + 1) (m, g) = none) :
    (¬ succ3 g → costHT1 s sk m st g = 0 ∧ costHT0 s sk m st g = 0 ∧
      costOwn s sk m st g = 0 ∧ costTerm s sk tree mark m i st g = 0 ∧
      (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
        (nextValAt quotes15 j : ℝ)) ∧
    (succ3 g → ¬ succ2 g → costHT0 s sk m st g = 0 ∧ costOwn s sk m st g = 0 ∧
      costTerm s sk tree mark m i st g = 0 ∧
      (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
        (nextValAt quotes15 j : ℝ)) ∧
    (succ3 g → succ2 g → ¬ succ1 g → costOwn s sk m st g = 0 ∧
      costTerm s sk tree mark m i st g = 0 ∧
      (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
        (nextValAt quotes15 j : ℝ)) ∧
    (succ3 g → succ2 g → succ1 g → ¬ succ0 g →
      costTerm s sk tree mark m i st g = 0 ∧
      (liveAt s sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤
        (nextValAt quotes15 j : ℝ)) ∧
    (succ3 g → succ2 g → succ1 g → succ0 g →
      costTerm s sk tree mark m i st g ≤ 154 ∧
      liveAt s sk tree mark (i + 1) (m, g) = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h3
    obtain ⟨e1, e0, eo, hfee, hlive⟩ := hf3 h3
    refine ⟨by unfold costHT1; rw [e1]; omega,
      by unfold costHT0; rw [e0, e1]; omega,
      by unfold costOwn; rw [eo, e0]; omega,
      by unfold costTerm; omega,
      elim_value_le_nextVal j _ hlive⟩
  · intro h3 h2
    obtain ⟨e0, eo, hfee, hlive⟩ := hf2 h3 h2
    refine ⟨by unfold costHT0; rw [e0]; omega,
      by unfold costOwn; rw [eo, e0]; omega,
      by unfold costTerm; omega,
      elim_value_le_nextVal j _ hlive⟩
  · intro h3 h2 h1
    obtain ⟨eo, hfee, hlive⟩ := hf1 h3 h2 h1
    refine ⟨by unfold costOwn; rw [eo]; omega,
      by unfold costTerm; omega,
      elim_value_le_nextVal j _ hlive⟩
  · intro h3 h2 h1 h0
    obtain ⟨hfee, hlive⟩ := hf0 h3 h2 h1 h0
    exact ⟨by unfold costTerm; omega, elim_value_le_nextVal j _ hlive⟩
  · intro h3 h2 h1 h0
    obtain ⟨hfee, hnone⟩ := hs0 h3 h2 h1 h0
    exact ⟨by unfold costTerm; omega, hnone⟩

#print axioms owner_whole_cache_hard_le
#print axioms owner_first_list_hard_le
#print axioms ht0_hard_budget_le
#print axioms ht1_hard_budget_le
#print axioms ht2_hard_budget_le
#print axioms stage_bad_sum_le
#print axioms hbad_of_four_defects
#print axioms stage_fail01_sum_le
#print axioms stage_fail23_sum_le
#print axioms hfail_01_of_five_defects
#print axioms hfail_23_of_five_defects
#print axioms nextVal_ge_one
#print axioms nextVal_eq_val_succ
#print axioms elim_value_le_nextVal
#print axioms hstop_of_collapsed_times

end
end Alias29.U2752.LogCap.Price
