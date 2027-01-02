import Uniform2752FinalPProductRankStep
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductPairsV2
import Uniform2752FinalPProductScalarV2
import Uniform2752QuietCellBank
import Uniform2754ChainDetailedDrop
/-!
Statement and proofs; built by the lead before landing.

Part 1 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
built) with the one-block rank step taken as the NAMED INPUT `[Fact (RankStepHolds sharedEBank)]`
(`Uniform2752FinalPProductRankStep`) in place of `RanksV2.rankGroup_step_le`, from
`retained_sector_step_le` (part 6) on. Namespace `Uniform2754.ChainDetailed.Product.StepsR`.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical BigOperators NNRat
noncomputable section

namespace StepsR

theorem mem_filter_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} {x : α} :
    x ∈ @Finset.filter α P instDec s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P instDec s x

theorem filter_subset_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    (s : Finset α) :
    @Finset.filter α P instDec s ⊆ s :=
  @Finset.filter_subset α P instDec s

theorem filter_congr_iff {α : Type} {P Q : α → Prop}
    {instP : DecidablePred P} {instQ : DecidablePred Q} {s : Finset α}
    (h : ∀ x ∈ s, P x ↔ Q x) :
    @Finset.filter α P instP s = @Finset.filter α Q instQ s :=
  @Finset.filter_congr α P Q instP instQ s h

theorem filter_eq_empty_iff' {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    @Finset.filter α P instDec s = ∅ ↔ ∀ x ∈ s, ¬ P x :=
  @Finset.filter_eq_empty_iff α P instDec s

theorem sum_filter_eq_sum_ite {α β : Type} [AddCommMonoid β]
    {P : α → Prop} {instDec : DecidablePred P} {s : Finset α} {f : α → β} :
    (∑ x ∈ @Finset.filter α P instDec s, f x) =
      ∑ x ∈ s, @ite _ (P x) (instDec x) (f x) 0 :=
  Finset.sum_filter _ _


/-- The narrower role rows used inside the step reduction (role 1: `A = ∅`, `|W| = 1`, `L = ∅`). -/
def RoleModeMatchN {H : Type} (A W L : Finset H) (outR : ℕ) (sw sh_bool : Bool) : Prop :=
  (outR = 0 ∧ sw = false ∧ sh_bool = false) ∨
  (outR = 1 ∧ sw = true ∧ sh_bool = false ∧ A = ∅ ∧ W.card = 1 ∧ L = ∅) ∨
  (outR = 2 ∧ sw = false ∧ sh_bool = true ∧ L.card = 1)

/-! ### Section 1: Exact Block Send-Entry Accounting and `fullFrom` Retention Equivalence -/

theorem width_16_or_32 {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1) :
    Event.width k = 16 ∨ Event.width k = 32 := by
  rcases hk with h0 | h1
  · have hkeq : k = 0 := Fin.ext h0
    subst hkeq; exact Or.inl rfl
  · have hkeq : k = 1 := Fin.ext h1
    subst hkeq; exact Or.inr rfl

theorem width_gt_one {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1) :
    1 < Event.width k := by
  rcases width_16_or_32 hk with h16 | h32 <;> omega

theorem rFee_eq_alphaOf {u : ℕ} (hu : Reentry.Width u) {b : ℕ} (hb : b < 11) :
    0 < (alphaOf u b).2 ∧
      Reentry.ChainBins.Group.rFee u b =
        ((alphaOf u b).1 : ℚ) / ((alphaOf u b).2 : ℚ) ∧
      (1 ≤ b → (1 : ℚ) ≤ ((alphaOf u b).1 : ℚ) / ((alphaOf u b).2 : ℚ)) := by
  interval_cases b <;> rcases hu with rfl | rfl | rfl <;>
    norm_num [Reentry.ChainBins.Group.rFee, Reentry.startRate, Reentry.num, Reentry.den, alphaOf]

theorem toll_eq_one_iff_used {p : Contacts.Path} {w : Contacts.Path} {b : ℕ} {rn : Reentry.Run}
    (hm : Reentry.Models p w (4 * b) rn) :
    rn.toll = 1 ↔ (rn ≠ .dark ∧ p.site (4 * b) ≠ w.site (4 * b)) := by
  have hcur := (Reentry.current w b hm).1
  cases rn with
  | dark =>
      simp [Reentry.Run.toll]
  | initial d =>
      have hcen : ((Reentry.Run.initial d).atSlot 0).central = true := by
        cases d <;> rfl
      have hsite : p.site (4 * b) = w.site (4 * b) := hcur.mpr hcen
      simp [Reentry.Run.toll, hsite]
  | joins i d =>
      have hncen : ((Reentry.Run.joins i d).atSlot 0).central = false := by
        dsimp only [Reentry.Run.atSlot]
        split_ifs <;> first | rfl | omega
      have hnsite : p.site (4 * b) ≠ w.site (4 * b) := by
        intro heq
        have ht := hcur.mp heq
        rw [hncen] at ht
        exact Bool.false_ne_true ht
      simp [Reentry.Run.toll, hnsite]
  | visit i =>
      have hncen : ((Reentry.Run.visit i).atSlot 0).central = false := by
        dsimp only [Reentry.Run.atSlot]
        split_ifs <;> first | rfl | omega
      have hnsite : p.site (4 * b) ≠ w.site (4 * b) := by
        intro heq
        have ht := hcur.mp heq
        rw [hncen] at ht
        exact Bool.false_ne_true ht
      simp [Reentry.Run.toll, hnsite]
  | send i =>
      have hncen : ((Reentry.Run.send i).atSlot 0).central = false := by
        dsimp only [Reentry.Run.atSlot]
        split_ifs <;> first | rfl | omega
      have hnsite : p.site (4 * b) ≠ w.site (4 * b) := by
        intro heq
        have ht := hcur.mp heq
        rw [hncen] at ht
        exact Bool.false_ne_true ht
      simp [Reentry.Run.toll, hnsite]

theorem wideCount_le_arrivals {H : Type} [Fintype H] (rn : H → Reentry.Run) :
    RankStep.wideCount rn ≤ Reentry.ChainBins.arrivals rn := by
  unfold RankStep.wideCount Reentry.ChainBins.arrivals
  refine Finset.card_le_card fun h hh => ?_
  have hw : (rn h).wide = true := (mem_filter_iff.mp hh).2
  refine mem_filter_iff.mpr ⟨Finset.mem_univ h, ?_⟩
  cases hr : rn h <;> rw [hr] at hw <;> simp [Reentry.Run.wide] at hw
  try rfl

/-- Exact per-block entry count identity: on a modeled block `b`, the 4-step `added` sum
    equals `arrivals rn - wideCount rn`. -/
theorem blockEntries_eq_arrivals_sub_wide {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Contacts.Path) (w : Contacts.Path) (b : ℕ) (rn : H → Reentry.Run)
    (hm : ∀ h : H, Reentry.Models (p h) w (4 * b) (rn h)) :
    (∑ d ∈ Finset.range 4,
      added (Reentry.paths p).count advance (w.cursor (4 * b + d))) =
    Reentry.ChainBins.arrivals rn - RankStep.wideCount rn := by
  have hblk := Contacts.blockLabels (Reentry.paths p) w (4 * b)
  have hused : Contacts.labels (Contacts.Used (Reentry.paths p) w) (4 * b) 4 =
      Reentry.ChainBins.arrivals rn := by
    simp only [Contacts.labels, Contacts.flag, Reentry.eventUsed p w hm]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    unfold Reentry.ChainBins.arrivals
    refine congrArg Finset.card (filter_congr_iff fun h _ => ?_)
    exact (toll_eq_one_iff_used (hm h)).symm
  have hextra : Contacts.labels (Contacts.Extra (Reentry.paths p) w) (4 * b) 4 =
      RankStep.wideCount rn := by
    simp only [Contacts.labels, Contacts.flag, Reentry.eventExtra p w hm]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    unfold RankStep.wideCount
    exact congrArg Finset.card (filter_congr_iff fun _ _ => Iff.rfl)
  rw [hused, hextra] at hblk
  omega

/-- On a modeled 11-block trajectory, `fullFrom p w j` holds iff every block `b ≥ j` is retained. -/
theorem fullFrom_iff_retained_ge {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Contacts.Path) (v : Word44) (R : Fin 11 → H → Reentry.Run)
    (hm : ∀ (b : Fin 11) (h : H),
      Reentry.Models (p h) (Contacts.fromRoute v) (4 * b.val) (R b h)) :
    ∀ j : ℕ, j < 11 →
      (Reentry.fullFrom p (Contacts.fromRoute v) j ↔
        ∀ b : Fin 11, j ≤ b.val → Reentry.ChainBins.retained (R b)) := by
  let w := Contacts.fromRoute v
  have h10 : Reentry.fullFrom p w 10 ↔ Reentry.ChainBins.retained (R ⟨10, by norm_num⟩) := by
    rw [Reentry.fullShift p w (by norm_num : 10 < 11),
      Reentry.ChainBins.keepIff (b := ⟨10, by norm_num⟩) (hm ⟨10, by norm_num⟩)]
    have hf11 : Reentry.fullFrom p w 11 ↔ Reentry.liveAt p w 44 := by
      constructor
      · intro hf; exact hf 44 (by norm_num) le_rfl
      · intro hl t hlo hhi
        have ht : t = 44 := by omega
        rwa [ht]
    rw [show 4 * (10 + 1) = 44 by norm_num, hf11]
  intro j hj11
  have haux : ∀ d : ℕ, d ≤ 10 →
      (Reentry.fullFrom p w (10 - d) ↔
        ∀ b : Fin 11, 10 - d ≤ b.val → Reentry.ChainBins.retained (R b)) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        rw [h10]
        constructor
        · intro hr b hb
          have hbeq : b = ⟨10, by norm_num⟩ := Fin.ext (by have := b.isLt; first | omega | (simp only [Fin.le_def, Fin.lt_def, Fin.val_mk] at *; omega))
          rwa [hbeq]
        · intro hall
          exact hall ⟨10, by norm_num⟩ le_rfl
    | succ d ih =>
        intro hd10
        have hd9 : d ≤ 9 := by omega
        let j' := 10 - (d + 1)
        have hj'_lt10 : j' < 10 := by dsimp only [j']; omega
        have hj'_succ : j' + 1 = 10 - d := by dsimp only [j']; omega
        change Reentry.fullFrom p w j' ↔
          ∀ b : Fin 11, j' ≤ b.val → Reentry.ChainBins.retained (R b)
        rw [Reentry.fullShift p w (by omega : j' < 11), hj'_succ, ih (by omega)]
        have hkeep := Reentry.ChainBins.keepIff (b := ⟨j', by omega⟩) (hm ⟨j', by omega⟩)
        try dsimp only at hkeep
        constructor
        · rintro ⟨hl0, hnd, hrest⟩ b hb
          rcases eq_or_lt_of_le hb with heq | hlt
          · have hbeq : b = ⟨j', by omega⟩ := Fin.ext heq.symm
            rw [hbeq, hkeep]
            have hnext_ret := hrest ⟨j' + 1, by omega⟩ (by first | omega | (simp only [Fin.le_def, Fin.lt_def, Fin.val_mk] at *; omega))
            have hkeep_next :=
              (Reentry.ChainBins.keepIff (b := ⟨j' + 1, by omega⟩)
                (hm ⟨j' + 1, by omega⟩)).mp hnext_ret
            exact ⟨hl0, hnd, hkeep_next.1⟩
          · exact hrest b (by omega)
        · intro hall
          have hcur := (hkeep.mp (hall ⟨j', by omega⟩ le_rfl))
          exact ⟨hcur.1, hcur.2.1, fun b hb => hall b (by omega)⟩
  have h1 := haux (10 - j) (by omega)
  rwa [show 10 - (10 - j) = j by omega] at h1

theorem fullFrom_iff_all_retained {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Contacts.Path) (v : Word44) (R : Fin 11 → H → Reentry.Run)
    (hm : ∀ (b : Fin 11) (h : H),
      Reentry.Models (p h) (Contacts.fromRoute v) (4 * b.val) (R b h)) :
    Reentry.fullFrom p (Contacts.fromRoute v) 0 ↔
      ∀ b : Fin 11, Reentry.ChainBins.retained (R b) := by
  rw [fullFrom_iff_retained_ge p v R hm 0 (by norm_num)]
  exact ⟨fun h b => h b (Nat.zero_le _), fun h b _ => h b⟩

/-- Depth-4 active helper count equals the number of helpers whose block-0 run is live at slot 3. -/
theorem count_four_eq_live_card {H : Type} [Fintype H] [DecidableEq H]
    (p : H → Contacts.Path) (v : Word44) (rn₀ : H → Reentry.Run)
    (hm₀ : ∀ h : H, Reentry.Models (p h) (Contacts.fromRoute v) 0 (rn₀ h)) :
    (Reentry.paths p).count ((Contacts.fromRoute v).cursor 4) =
      (Finset.univ.filter fun h : H => ((rn₀ h).atSlot 3).live = true).card := by
  let w := Contacts.fromRoute v
  have hcnt : (Reentry.paths p).count (w.cursor 4) =
      (Finset.univ.filter fun h : H => (p h).site 4 = w.site 4).card :=
    (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl).trans
      (sum_filter_eq_sum_ite.symm.trans (Finset.card_eq_sum_ones _).symm)
  rw [hcnt]
  refine congrArg Finset.card (filter_congr_iff fun h _ => ?_)
  have hsc := Reentry.sameCenter (p h) w 0 4
  rw [Nat.zero_add] at hsc
  rw [← hsc, ← Reentry.carry (p h) w 0 3, (hm₀ h).2 3 (by norm_num)]

/-- Terminal center count at `t = 44` on any `a ∈ piFinset (recSet k z K R 11)` equals `s₁₁.k`. -/
theorem count_end_eq_recStatus_k (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    {a : Fin q → Reentry.Core k} (ha : a ∈ Fintype.piFinset (recSet k z K R 11)) :
    (Reentry.paths (Reentry.routeOf k ∘ a)).count
      ((Contacts.fromRoute (Reentry.coreWord k z)).cursor 44) =
    (statusToMix 11 (recStatus K R 11)).k := by
  have hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty :=
    fun h => ⟨a h, Fintype.mem_piFinset.mp ha h⟩
  rw [count_end_eq, statusToMix_k]
  refine congrArg Finset.card (filter_congr_iff fun h _ => ?_)
  have hhist := recSet_history k z K R h 11 le_rfl (hne h)
  exact (hhist.1 (a h) (Fintype.mem_piFinset.mp ha h)).trans (live_iff_centered _)

/-- On `a ∈ piFinset (recSet k z K R 11)`, `arrivals (R b) = noncentralActCount K R b`. -/
theorem arrivals_eq_noncentralActCount (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    (hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty) (b : Fin 11) :
    Reentry.ChainBins.arrivals (R b) = noncentralActCount K R b := by
  obtain ⟨a, ha⟩ : (Fintype.piFinset (recSet k z K R 11)).Nonempty :=
    Fintype.piFinset_nonempty.mpr hne
  have ha_mem := Fintype.mem_piFinset.mp ha
  unfold Reentry.ChainBins.arrivals noncentralActCount
  refine congrArg Finset.card (filter_congr_iff fun h _ => ?_)
  have ha_b : a h ∈ recSet k z K R b.val h :=
    recSet_subset_le k z K R b.isLt.le h (ha_mem h)
  have hm_b : Reentry.Models (Reentry.routeOf k (a h))
      (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b.val) (R b h) :=
    ((mem_recSet_eleven_iff k z K R h (a h)).mp (ha_mem h)).2 b
  have hhist_b := recSet_history k z K R h b.val b.isLt.le ⟨a h, ha_b⟩
  rw [toll_eq_one_iff_used hm_b]
  have hsite_iff :
      (Reentry.routeOf k (a h)).site (4 * b.val) =
        (Contacts.fromRoute (Reentry.coreWord k z)).site (4 * b.val) ↔
      Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) = .center :=
    (hhist_b.1 (a h) ha_b).trans
      ((live_iff_centered _).trans (kind_eq_center_iff b.val _).symm)
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun hc => h2 (hsite_iff.mpr hc), h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun hc => h1 (hsite_iff.mp hc)⟩⟩


/-- Exact `suffixMass` factorization from block `j` to `11` on a modeled suffix. -/
theorem suffixMass_eq_prod_from (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (z : Reentry.Core k)
    (R : Fin 11 → Fin q → Reentry.Run)
    (hm : ∀ (b : Fin 11) (h : Fin q),
      Reentry.Models (Reentry.routeOf k (a h))
        (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b.val) (R b h))
    (ys : Reentry.Strip (Fin q)) :
    ∀ j ≤ 11,
      suffixMass k a (Reentry.coreWord k z) j ys =
        ∏ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val),
          ((Reentry.Frame.outcome b.val (R b) (ys b) : ℚ) / (Paths.radix b.val : ℚ)) := by
  let v := Reentry.coreWord k z
  let p := Reentry.routeOf k ∘ a
  intro j hj11
  induction hj11 using Nat.decreasingInduction with
  | self =>
      have hemp : (Finset.univ : Finset (Fin 11)).filter (fun b => 11 ≤ b.val) = ∅ := by
        ext b; simp [Nat.not_le.mpr b.isLt]
      rw [hemp, Finset.prod_empty]
      simp [suffixMass, Reentry.future, Lanes.mass]
  | of_succ j hj ih =>
      have hlen : 11 - j = (11 - (j + 1)) + 1 := by omega
      unfold suffixMass at ih ⊢
      rw [Reentry.future, hlen, List.range'_succ, List.map_cons,
        Lanes.mass, List.map_cons, List.prod_cons]
      change Lanes.frac (Reentry.column p v ys j) *
          Lanes.mass (Reentry.future p v (j + 1) ys) = _
      rw [ih]
      have hcol : Reentry.column p v ys j =
          Reentry.directionFrame p (Contacts.fromRoute v) j (ys ⟨j, hj⟩) := by
        unfold Reentry.column; exact dif_pos hj
      have hfrac : Lanes.frac (Reentry.column p v ys j) =
          (Reentry.Frame.outcome j (R ⟨j, hj⟩) (ys ⟨j, hj⟩) : ℚ) / (Paths.radix j : ℚ) := by
        rw [hcol]
        unfold Lanes.frac
        rw [Reentry.frameValue p v (hm ⟨j, hj⟩) (ys ⟨j, hj⟩)]
        try rfl
      rw [hfrac]
      have hins : (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val) =
          insert ⟨j, hj⟩ ((Finset.univ : Finset (Fin 11)).filter (fun b => j + 1 ≤ b.val)) := by
        ext b
        simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨j, hj⟩ : Fin 11) ∉
          (Finset.univ : Finset (Fin 11)).filter (fun b => j + 1 ≤ b.val) := by
        simp
      rw [hins, Finset.prod_insert hnot]

/-- Exact `suffixEntries` formula on `a ∈ piFinset (recSet k z K R 11)`. -/
theorem suffixEntries_zero_eq_sum (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run)
    {a : Fin q → Reentry.Core k} (ha : a ∈ Fintype.piFinset (recSet k z K R 11)) :
    Reentry.suffixEntries k a (Reentry.coreWord k z) 0 =
      ∑ b : Fin 11, (noncentralActCount K R b - RankStep.wideCount (R b)) := by
  have hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty :=
    fun h => ⟨a h, Fintype.mem_piFinset.mp ha h⟩
  have hm : ∀ (b : Fin 11) (h : Fin q),
      Reentry.Models (Reentry.routeOf k (a h))
        (Contacts.fromRoute (Reentry.coreWord k z)) (4 * b.val) (R b h) :=
    fun b h => ((mem_recSet_eleven_iff k z K R h (a h)).mp (Fintype.mem_piFinset.mp ha h)).2 b
  unfold Reentry.suffixEntries
  have hico : Finset.Ico 0 11 = (Finset.univ : Finset (Fin 11)).image Fin.val := by
    ext x
    simp only [Finset.mem_Ico, Nat.zero_le, true_and, Finset.mem_image, Finset.mem_univ]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.isLt⟩
  rw [hico, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [blockEntries_eq_arrivals_sub_wide (Reentry.routeOf k ∘ a) _ b.val (R b) (hm b),
    arrivals_eq_noncentralActCount k z K R hne b]

/-! ### Section 2: Prefix Plain-Run Tree Operators (`extRun`, `snocRun`, `prefixApply`) -/

/-- Pad a `j`-block plain-run prefix with `.dark` on blocks `≥ j`. -/
def extRun {q j : ℕ} (Rp : Fin j → Fin q → Reentry.Run) : Fin 11 → Fin q → Reentry.Run :=
  fun b h => if hb : b.val < j then Rp ⟨b.val, hb⟩ h else .dark

/-- Append a single block run vector `rn` to a `j`-block prefix `Rp`. -/
def snocRun {q j : ℕ} (Rp : Fin j → Fin q → Reentry.Run) (rn : Fin q → Reentry.Run) :
    Fin (j + 1) → Fin q → Reentry.Run :=
  fun b h => if hb : b.val < j then Rp ⟨b.val, hb⟩ h else rn h

theorem extRun_eleven {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) :
    extRun R = R := by
  funext b h
  unfold extRun
  exact dif_pos b.isLt

theorem extRun_snoc_lt {q j : ℕ} (Rp : Fin j → Fin q → Reentry.Run)
    (rn : Fin q → Reentry.Run) {b : Fin 11} (hb : b.val < j) (h : Fin q) :
    extRun (snocRun Rp rn) b h = extRun Rp b h := by
  unfold extRun snocRun
  rw [dif_pos (Nat.lt_succ_of_lt hb), dif_pos hb, dif_pos hb]

theorem extRun_snoc_eq {q j : ℕ} (Rp : Fin j → Fin q → Reentry.Run)
    (rn : Fin q → Reentry.Run) (hj : j < 11) (h : Fin q) :
    extRun (snocRun Rp rn) ⟨j, hj⟩ h = rn h := by
  unfold extRun snocRun
  rw [dif_pos (Nat.lt_succ_self j), dif_neg (Nat.lt_irrefl j)]

theorem recSet_congr_prefix (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) (R₁ R₂ : Fin 11 → Fin q → Reentry.Run) :
    ∀ n ≤ 11, (∀ b : Fin 11, b.val < n → R₁ b = R₂ b) →
      ∀ h : Fin q, recSet k z K R₁ n h = recSet k z K R₂ n h
  | 0, _, _, _ => rfl
  | n + 1, hn11, heq, h => by
      have hn : n < 11 := by omega
      unfold recSet
      rw [dif_pos hn, dif_pos hn,
        recSet_congr_prefix k z K R₁ R₂ n hn.le (fun b hb => heq b (Nat.lt_succ_of_lt hb)) h,
        heq ⟨n, hn⟩ (Nat.lt_succ_self n)]

theorem recOrdStatus_congr_prefix {q : ℕ} (K : Finset (Fin q))
    (R₁ R₂ : Fin 11 → Fin q → Reentry.Run) :
    ∀ n ≤ 11, (∀ b : Fin 11, b.val < n → R₁ b = R₂ b) →
      ∀ h : Fin q, recOrdStatus K R₁ n h = recOrdStatus K R₂ n h
  | 0, _, _, _ => rfl
  | n + 1, hn11, heq, h => by
      have hn : n < 11 := by omega
      unfold recOrdStatus
      rw [dif_pos hn, dif_pos hn,
        recOrdStatus_congr_prefix K R₁ R₂ n hn.le (fun b hb => heq b (Nat.lt_succ_of_lt hb)) h,
        heq ⟨n, hn⟩ (Nat.lt_succ_self n)]

theorem recStatus_congr_prefix {q : ℕ} (K : Finset (Fin q))
    (R₁ R₂ : Fin 11 → Fin q → Reentry.Run) {n : ℕ} (hn : n ≤ 11)
    (heq : ∀ b : Fin 11, b.val < n → R₁ b = R₂ b) :
    recStatus K R₁ n = recStatus K R₂ n := by
  funext h
  unfold recStatus
  rw [recOrdStatus_congr_prefix K R₁ R₂ n hn heq h]

theorem recSlotPrice_congr_prefix (k : Fin 3) {q : ℕ} (K : Finset (Fin q))
    (R₁ R₂ : Fin 11 → Fin q → Reentry.Run) {n : ℕ} (hn : n ≤ 11)
    (heq : ∀ b : Fin 11, b.val < n → R₁ b = R₂ b) (h : Fin q) :
    recSlotPrice k K R₁ h n = recSlotPrice k K R₂ h n := by
  unfold recSlotPrice
  refine Finset.prod_congr rfl fun b hb => ?_
  have hlt : b.val < n := (mem_filter_iff.mp hb).2
  rw [recStatus_congr_prefix K R₁ R₂ (hlt.le.trans hn) (fun b' hb' => heq b' (hb'.trans hlt)),
    heq b hlt]

theorem noncentralActCount_congr_prefix {q : ℕ} (K : Finset (Fin q))
    (R₁ R₂ : Fin 11 → Fin q → Reentry.Run) {b : Fin 11}
    (heq : ∀ b' : Fin 11, b'.val ≤ b.val → R₁ b' = R₂ b') :
    noncentralActCount K R₁ b = noncentralActCount K R₂ b := by
  unfold noncentralActCount
  rw [recStatus_congr_prefix K R₁ R₂ b.isLt.le (fun b' hb' => heq b' hb'.le),
    heq b le_rfl]

/-- Linear block-`b` survival expectation `P_b(rn) = E_z[Frame.outcome b rn z / radix b]`. -/
def blockLinProb {q : ℕ} (b : ℕ) (rn : Fin q → Reentry.Run) : ℚ :=
  (∑ z : Fin q → Fin (Paths.radix b),
    (Reentry.Frame.outcome b rn z : ℚ) / (Paths.radix b : ℚ)) /
  (Paths.radix b : ℚ) ^ q

theorem blockLinProb_nonneg {q : ℕ} (b : ℕ) (rn : Fin q → Reentry.Run) :
    0 ≤ blockLinProb b rn := by
  unfold blockLinProb
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by positivity)

/-- One-block averaged `rowV2` step operator (incorporating the `analyticQuotaU` split at `b = 3`). -/
def stepRowAvg (u : ℕ) {q : ℕ} (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (V : ℕ → ℚ) : ℕ → ℚ :=
  if b = 3 then
    let s₃ := min q (st.k + st.x + st.y + st.h + st.w + t)
    fun r =>
      ∑ v_q : Fin 4,
        analyticQuotaU u q s₃ v_q *
          ((∑ z : Fin q → Fin (Paths.radix 3), rowV2 3 m r v_q.val rn z V) /
            (Paths.radix 3 : ℚ) ^ q)
  else
    fun r =>
      (∑ z : Fin q → Fin (Paths.radix b), rowV2 b m r 0 rn z V) /
        (Paths.radix b : ℚ) ^ q

/-- Prefix composition of `stepRowAvg` along `Rp : Fin j → Fin q → Reentry.Run`. -/
def prefixApply (u : ℕ) {q : ℕ} (K : Finset (Fin q)) :
    {j : ℕ} → (Fin j → Fin q → Reentry.Run) → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, _, V => V
  | j + 1, Rp', V =>
      let Rp : Fin j → Fin q → Reentry.Run :=
        fun b => Rp' ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
      let rn_j : Fin q → Reentry.Run := Rp' ⟨j, Nat.lt_succ_self j⟩
      let g_j := recStatus K (extRun Rp) j
      let st_j := statusToMix j g_j
      let m_j := (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind j (g_j h) ≠ .center ∧ rn_j h ≠ .dark).card
      let t_j := (Finset.univ.filter fun h : Fin q =>
        (Reentry.Paired.ChainHistory.kind j (g_j h) = .free ∨
         Reentry.Paired.ChainHistory.kind j (g_j h) = .older) ∧ rn_j h ≠ .dark).card
      prefixApply u K Rp (stepRowAvg u j st_j m_j t_j rn_j V)

theorem prefixApply_snoc (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (rn_j : Fin q → Reentry.Run) (V : ℕ → ℚ) :
    prefixApply u K (snocRun Rp rn_j) V =
      let g_j := recStatus K (extRun Rp) j
      let st_j := statusToMix j g_j
      let m_j := (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind j (g_j h) ≠ .center ∧ rn_j h ≠ .dark).card
      let t_j := (Finset.univ.filter fun h : Fin q =>
        (Reentry.Paired.ChainHistory.kind j (g_j h) = .free ∨
         Reentry.Paired.ChainHistory.kind j (g_j h) = .older) ∧ rn_j h ≠ .dark).card
      prefixApply u K Rp (stepRowAvg u j st_j m_j t_j rn_j V) := by
  rw [prefixApply]
  have hpre : (fun b : Fin j => snocRun Rp rn_j ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) = Rp := by
    funext b h; unfold snocRun; exact dif_pos b.isLt
  have hlast : snocRun Rp rn_j ⟨j, Nat.lt_succ_self j⟩ = rn_j := by
    funext h; unfold snocRun; exact dif_neg (Nat.lt_irrefl j)
  simp only [hpre, hlast]

/-- Prefix scalar weight `(∏_h rootMass * recSlotPrice) * (39/40)^(q - K.card) * ∏_{b < j} ρ^(m_b)`. -/
def prefixFactor (k : Fin 3) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) : ℚ :=
  let R := extRun Rp
  (∏ h : Fin q, Reentry.rootMass (Event.width k) K h * recSlotPrice k K R h j) *
    ((39 : ℚ) / 40) ^ (q - K.card) *
    (∏ b : Fin j,
      let g_b := recStatus K R b.val
      let m_b := (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind b.val (g_b h) ≠ .center ∧ Rp b h ≠ .dark).card
      rho ^ m_b)

theorem prefixFactor_nonneg (k : Fin 3) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) :
    0 ≤ prefixFactor k K Rp := by
  unfold prefixFactor
  refine mul_nonneg (mul_nonneg ?_ (by positivity))
    (Finset.prod_nonneg fun _ _ => pow_nonneg (by unfold rho; norm_num) _)
  refine Finset.prod_nonneg fun h _ => mul_nonneg ?_ (recSlotPrice_nonneg k K _ h j)
  unfold Reentry.rootMass; split_ifs <;> positivity

theorem prefixFactor_snoc (k : Fin 3) {q j : ℕ} (hj : j < 11) (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (rn_j : Fin q → Reentry.Run) :
    prefixFactor k K (snocRun Rp rn_j) =
      let g_j := recStatus K (extRun Rp) j
      let m_j := (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind j (g_j h) ≠ .center ∧ rn_j h ≠ .dark).card
      prefixFactor k K Rp *
        ((∏ h : Fin q,
          Reentry.Paired.ChainHistory.price (g_j h) (Event.width k) j (.plain (rn_j h))) *
          rho ^ m_j) := by
  unfold prefixFactor
  have hheq : ∀ b : Fin 11, b.val < j → extRun (snocRun Rp rn_j) b = extRun Rp b := by
    intro b hb; funext h; exact extRun_snoc_lt Rp rn_j hb h
  have hprice_h : ∀ h : Fin q,
      recSlotPrice k K (extRun (snocRun Rp rn_j)) h (j + 1) =
        recSlotPrice k K (extRun Rp) h j *
          Reentry.Paired.ChainHistory.price (recStatus K (extRun Rp) j h)
            (Event.width k) j (.plain (rn_j h)) := by
    intro h
    rw [recSlotPrice_succ k K _ h hj,
      recSlotPrice_congr_prefix k K _ _ hj.le hheq h,
      recStatus_congr_prefix K _ _ hj.le hheq,
      extRun_snoc_eq Rp rn_j hj h]
  have hprod_h :
      (∏ h : Fin q,
        Reentry.rootMass (Event.width k) K h *
          recSlotPrice k K (extRun (snocRun Rp rn_j)) h (j + 1)) =
      (∏ h : Fin q,
        Reentry.rootMass (Event.width k) K h * recSlotPrice k K (extRun Rp) h j) *
      (∏ h : Fin q,
        Reentry.Paired.ChainHistory.price (recStatus K (extRun Rp) j h)
          (Event.width k) j (.plain (rn_j h))) := by
    simp_rw [hprice_h, ← mul_assoc]
    exact Finset.prod_mul_distrib
  have hprod_b :
      (∏ b : Fin (j + 1),
        let g_b := recStatus K (extRun (snocRun Rp rn_j)) b.val
        let m_b := (Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (g_b h) ≠ .center ∧
            snocRun Rp rn_j b h ≠ .dark).card
        rho ^ m_b) =
      (∏ b : Fin j,
        let g_b := recStatus K (extRun Rp) b.val
        let m_b := (Finset.univ.filter fun h : Fin q =>
          Reentry.Paired.ChainHistory.kind b.val (g_b h) ≠ .center ∧ Rp b h ≠ .dark).card
        rho ^ m_b) *
      rho ^ (Finset.univ.filter fun h : Fin q =>
        Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h) ≠ .center ∧
          rn_j h ≠ .dark).card := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun b _ => ?_
      dsimp only [Fin.coe_castSucc]
      have hgb : recStatus K (extRun (snocRun Rp rn_j)) b.val =
          recStatus K (extRun Rp) b.val :=
        recStatus_congr_prefix K _ _ (b.isLt.le.trans hj.le)
          (fun b' hb' => hheq b' (lt_trans hb' b.isLt))
      have hrb : snocRun Rp rn_j b.castSucc = Rp b := by
        funext h; unfold snocRun; exact dif_pos b.isLt
      rw [hgb, hrb]
    · dsimp only [Fin.val_last]
      have hgj : recStatus K (extRun (snocRun Rp rn_j)) j = recStatus K (extRun Rp) j :=
        recStatus_congr_prefix K _ _ hj.le hheq
      have hrj : snocRun Rp rn_j (Fin.last j) = rn_j := by
        funext h; unfold snocRun; exact dif_neg (Nat.lt_irrefl j)
      simp only [hgj, hrj]
  dsimp only at hprod_b ⊢
  rw [hprod_h, hprod_b]
  try ring

/-- Normalized `CstPhysV2` continuation `CstPhysV2 k q Oe j s r / 2^(40 + 12 * (11 - j))`. -/
def scaledCst (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (j : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
  CstPhysV2 k q Oe j s r / (2 : ℚ) ^ (40 + 12 * (11 - j))

/-- Invariant carried along admissible plain-run prefixes `Rp : Fin j → Fin q → Reentry.Run`. -/
def ValidPrefix (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) : Prop :=
  j ≤ 11 ∧ K.card ≤ 8 ∧
  ∀ b : Fin j,
    let g_b := recStatus K (extRun Rp) b.val
    let m_b := (Finset.univ.filter fun h : Fin q =>
      Reentry.Paired.ChainHistory.kind b.val (g_b h) ≠ .center ∧ Rp b h ≠ .dark).card
    (∀ h : Fin q, Reentry.Paired.Choice.plain (Rp b h) ∈
      Reentry.ChainBins.choices u b.val (Reentry.Paired.ChainHistory.kind b.val (g_b h))) ∧
    (statusToMix b.val g_b).k + m_b ≤ 8

theorem validPrefix_zero (u : ℕ) {q : ℕ} {K : Finset (Fin q)} (hK8 : K.card ≤ 8)
    (Rp₀ : Fin 0 → Fin q → Reentry.Run) :
    ValidPrefix u K Rp₀ :=
  ⟨Nat.zero_le 11, hK8, fun b => Fin.elim0 b⟩

theorem active_valid {s : ℕ} {fl : Bool} {r : Reentry.Run} (h : r ∈ Reentry.activeRuns s fl) :
    r.valid := by
  obtain ⟨i, g, m⟩ := List.mem_flatMap.mp h
  have hi : i < 4 := List.mem_range.mp (List.mem_filter.mp g).1
  simp only [Reentry.inRuns, Reentry.streaks, List.mem_cons, List.mem_map, List.mem_append,
    List.mem_filter, List.mem_range, List.not_mem_nil, or_false, decide_eq_true_eq] at m
  rcases m with rfl | rfl | ⟨j, hj, rfl⟩
  · exact hi
  · exact hi
  · show i < j ∧ j ≤ 4
    rcases hj with ⟨h1, h2⟩ | h1
    · have h2' : i + 1 ≤ j := by first | exact of_decide_eq_true h2 | exact h2 | omega
      omega
    · omega

theorem run_valid_of_mem_choices {u b : ℕ} {c : Reentry.Paired.ChainHistory.Kind} {rn : Reentry.Run}
    (hm : Reentry.Paired.Choice.plain rn ∈ Reentry.ChainBins.choices u b c) :
    rn.valid := by
  unfold Reentry.ChainBins.choices at hm
  obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
  cases heq
  by_cases hc : c = .center
  · rw [if_pos hc] at hr'
    unfold Reentry.rootRuns at hr'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr'
    change d ≤ 4
    simp only [Reentry.streaks, List.mem_append, List.mem_filter, List.mem_range,
      List.mem_singleton, decide_eq_true_eq] at hd
    omega
  · rw [if_neg hc, List.mem_cons] at hr'
    rcases hr' with rfl | hact
    · trivial
    · rcases List.mem_append.mp hact with h1 | h2
      · exact active_valid h1
      · exact active_valid h2

theorem center_not_dark_of_mem_choices {u b : ℕ} {rn : Reentry.Run}
    (hm : Reentry.Paired.Choice.plain rn ∈ Reentry.ChainBins.choices u b .center) :
    rn ≠ .dark := by
  unfold Reentry.ChainBins.choices at hm
  rw [if_pos rfl] at hm
  obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
  cases heq
  unfold Reentry.rootRuns at hr'
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr'
  intro h; cases h

theorem center_not_wide_of_mem_choices {u b : ℕ} {rn : Reentry.Run}
    (hm : Reentry.Paired.Choice.plain rn ∈ Reentry.ChainBins.choices u b .center) :
    rn.wide = false := by
  unfold Reentry.ChainBins.choices at hm
  rw [if_pos rfl] at hm
  obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
  cases heq
  unfold Reentry.rootRuns at hr'
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr'
  rfl

theorem blockZero_noncentral_dark {u b : ℕ} (hb0 : b = 0)
    {c : Reentry.Paired.ChainHistory.Kind} (hc : c ≠ .center) {rn : Reentry.Run}
    (hm : Reentry.Paired.Choice.plain rn ∈ Reentry.ChainBins.choices u b c) :
    rn = .dark := by
  subst hb0
  unfold Reentry.ChainBins.choices at hm
  rw [if_neg hc] at hm
  have hst : Reentry.starts u 0 = 4 := if_pos rfl
  have hact_nil : ∀ fl : Bool, Reentry.activeRuns 4 fl = [] := by
    intro fl
    unfold Reentry.activeRuns
    cases fl <;> decide
  rw [hst, hact_nil false, hact_nil true] at hm
  simp only [List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at hm
  cases hm
  try rfl

/-- Every prefix satisfying `ValidPrefix` has `(statusToMix j g_j).k ≤ 8` and block-0 live cap `≤ 8`. -/
theorem validPrefix_k_le_eight {u q j : ℕ} {K : Finset (Fin q)}
    {Rp : Fin j → Fin q → Reentry.Run} (hvp : ValidPrefix u K Rp) :
    (statusToMix j (recStatus K (extRun Rp) j)).k ≤ 8 ∧
      ∀ b : Fin j, b.val = 0 →
        (Finset.univ.filter fun h : Fin q => ((Rp b h).atSlot 3).live = true).card ≤ 8 := by
  obtain ⟨hj11, hK8, hall⟩ := hvp
  have hb0_cap : ∀ b : Fin j, b.val = 0 →
      (Finset.univ.filter fun h : Fin q => ((Rp b h).atSlot 3).live = true).card ≤ 8 := by
    intro b hb0
    have hsub : (Finset.univ.filter fun h : Fin q => ((Rp b h).atSlot 3).live = true) ⊆ K := by
      intro h hh
      have hlive : ((Rp b h).atSlot 3).live = true := (mem_filter_iff.mp hh).2
      by_contra hnK
      have hg0 : recStatus K (extRun Rp) b.val h = .pending := by
        rw [hb0, recStatus_zero]
        unfold Reentry.Paired.rootGroup
        exact if_neg hnK
      have hk0 : Reentry.Paired.ChainHistory.kind b.val (recStatus K (extRun Rp) b.val h) ≠ .center := by
        rw [hg0]; intro hc; cases hc
      have hdark := blockZero_noncentral_dark hb0 hk0 ((hall b).1 h)
      rw [hdark] at hlive
      cases hlive
    exact (Finset.card_le_card hsub).trans hK8
  refine ⟨?_, hb0_cap⟩
  cases j with
  | zero =>
      have hk0_eq : (statusToMix 0 (recStatus K (extRun Rp) 0)).k = K.card := by
        rw [statusToMix_k]
        refine congrArg Finset.card ?_
        ext h
        rw [mem_filter_iff, recStatus_zero]
        unfold Reentry.Paired.rootGroup
        by_cases hh : h ∈ K <;> simp [hh]
      rw [hk0_eq]; exact hK8
  | succ j' =>
      let b_last : Fin (j' + 1) := ⟨j', Nat.lt_succ_self j'⟩
      obtain ⟨hch_last, hkm_last⟩ := hall b_last
      have hj'_lt11 : j' < 11 := by omega
      have hsub_live :
          (Finset.univ.filter fun h : Fin q =>
            recStatus K (extRun Rp) (j' + 1) h = .centered) ⊆
          (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) = .center) ∪
          (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) ≠ .center ∧
              Rp b_last h ≠ .dark) := by
        intro h hh
        have hcen1 : recStatus K (extRun Rp) (j' + 1) h = .centered :=
          (mem_filter_iff.mp hh).2
        have hr_eq : extRun Rp ⟨j', hj'_lt11⟩ h = Rp b_last h := by
          unfold extRun; exact dif_pos (Nat.lt_succ_self j')
        have hv : (extRun Rp ⟨j', hj'_lt11⟩ h).valid := by
          rw [hr_eq]; exact run_valid_of_mem_choices (hch_last h)
        rw [recStatus_succ K (extRun Rp) hj'_lt11 h hv, hr_eq] at hcen1
        by_cases hkc : Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) = .center
        · apply Finset.mem_union_left
          exact mem_filter_iff.mpr ⟨Finset.mem_univ h, hkc⟩
        · apply Finset.mem_union_right
          refine mem_filter_iff.mpr ⟨Finset.mem_univ h, hkc, ?_⟩
          intro hdark
          rw [hdark] at hcen1
          have hsame : recStatus K (extRun Rp) j' h = .centered := by
            simpa [Reentry.Paired.Status.after, Reentry.Paired.Choice.shape] using hcen1
          exact hkc ((kind_eq_center_iff j' _).mpr hsame)
      rw [statusToMix_k]
      have hk_prev : (statusToMix j' (recStatus K (extRun Rp) j')).k =
          (Finset.univ.filter fun h : Fin q =>
            Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) = .center).card := rfl
      calc (Finset.univ.filter fun h : Fin q =>
              recStatus K (extRun Rp) (j' + 1) h = .centered).card
          ≤ ((Finset.univ.filter fun h : Fin q =>
                Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) = .center) ∪
              (Finset.univ.filter fun h : Fin q =>
                Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) ≠ .center ∧
                  Rp b_last h ≠ .dark)).card := Finset.card_le_card hsub_live
        _ ≤ (statusToMix j' (recStatus K (extRun Rp) j')).k +
              (Finset.univ.filter fun h : Fin q =>
                Reentry.Paired.ChainHistory.kind j' (recStatus K (extRun Rp) j' h) ≠ .center ∧
                  Rp b_last h ≠ .dark).card := by
            rw [hk_prev]; exact Finset.card_union_le _ _
        _ ≤ 8 := hkm_last

/-- Early-block state vanishing invariants on any `OrdStatus j` (`s.w = 0` for `j ≤ 2`, `s.h = 0` for `j ≤ 1`). -/
theorem ordStatus_early_pools {q j : ℕ} (o : Fin q → OrdStatus j) :
    let s_kind := fun h : Fin q => Reentry.Paired.ChainHistory.kind j (o h).toStatus
    (j = 0 →
      Reentry.ChainBins.Group.pool s_kind .one = ∅ ∧
      Reentry.ChainBins.Group.pool s_kind .two = ∅ ∧
      Reentry.ChainBins.Group.pool s_kind .fresh = ∅ ∧
      Reentry.ChainBins.Group.pool s_kind .older = ∅) ∧
    (j ≤ 1 → Reentry.ChainBins.Group.pool s_kind .fresh = ∅) ∧
    (j ≤ 2 → Reentry.ChainBins.Group.pool s_kind .older = ∅) := by
  try dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hj0
    subst hj0
    have hcases : ∀ h : Fin q,
        Reentry.Paired.ChainHistory.kind 0 (o h).toStatus = .center ∨
          Reentry.Paired.ChainHistory.kind 0 (o h).toStatus = .free := by
      intro h
      rcases o h with _ | (⟨⟩ | ⟨a, _, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Fin.elim0 a
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Finset.eq_empty_iff_forall_notMem]; intro h hh;
       have hk := (mem_filter_iff.mp hh).2; dsimp only at hk;
       rcases hcases h with hc | hc <;> rw [hk] at hc <;> cases hc)
  · intro hj1
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h hh
    have hk := (mem_filter_iff.mp hh).2
    dsimp only at hk
    generalize o h = oh at hk
    rcases oh with _ | (⟨⟩ | ⟨a, i, r2⟩)
    · cases hk
    · cases hk
    · change Reentry.Paired.ChainHistory.ageKind (j - a.val) i.val (if r2 then 2 else 1) = .fresh at hk
      simp only [Reentry.Paired.ChainHistory.ageKind] at hk
      have hblk : 1 ≤ Reentry.Paired.DeltaReturn.blocks i.val (if r2 then 2 else 1) := by
        unfold Reentry.Paired.DeltaReturn.blocks; split_ifs <;> omega
      split_ifs at hk hblk <;> first | omega | cases hk
  · intro hj2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro h hh
    have hk := (mem_filter_iff.mp hh).2
    dsimp only at hk
    generalize o h = oh at hk
    rcases oh with _ | (⟨⟩ | ⟨a, i, r2⟩)
    · cases hk
    · cases hk
    · change Reentry.Paired.ChainHistory.ageKind (j - a.val) i.val (if r2 then 2 else 1) = .older at hk
      simp only [Reentry.Paired.ChainHistory.ageKind] at hk
      have hblk : 1 ≤ Reentry.Paired.DeltaReturn.blocks i.val (if r2 then 2 else 1) := by
        unfold Reentry.Paired.DeltaReturn.blocks; split_ifs <;> omega
      split_ifs at hk hblk <;> first | omega | cases hk

/-! ### Linearity, Monotonicity, and Constant-Function Evaluation of `rowV2` and `prefixApply` -/


#print axioms prefixApply_snoc
#print axioms prefixFactor_snoc
#print axioms validPrefix_k_le_eight
#print axioms ordStatus_early_pools

end StepsR
end
end Uniform2754.ChainDetailed.Product
