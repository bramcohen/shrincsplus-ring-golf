import Uniform2752QuietSlotRows
import Uniform2752QuietPairOK
import Uniform2752QuietAllSlots
import Uniform2752WitnessSlots
import Uniform2752QuietKindList
import Uniform2752QuietBridge
import Uniform2752QuietKindPred
import Uniform2752FinalPModelTermV2
import Uniform2752WitnessMass
import Uniform2752FinalPGuardBank

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem pending_of_nonhistory (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (h : Fin q) (hmd : w.2.2.1 h ≠ SlotModeV2.history) :
    (w.2.1 h).toStatus = Paired.Status.pending := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  rcases hmd' : w.2.2.1 h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩
  · exact absurd hmd' hmd
  · exact ((hsingle h).2.1 hmd').1
  · exact ((hsingle h).2.2 hmd').2.1
  · rcases hpair m with ⟨hF₁, _⟩ | ⟨_, h₁, h₂, _, hF₁, _, hg₁, _, _⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩
      exact (notMem_empty h this).elim
    · have hh₁ : h = h₁ := mem_singleton.mp (hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩)
      rw [hh₁]
      exact hg₁
  · rcases hpair m with ⟨_, hF₂⟩ | ⟨_, h₁, h₂, _, _, hF₂, _, hg₂, _⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩
      exact (notMem_empty h this).elim
    · have hh₂ : h = h₂ := mem_singleton.mp (hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩)
      rw [hh₂]
      exact hg₂

theorem coupled_of_active (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (m : Fin 4) (hm : m ∈ activePairSlots w) :
    CoupledPair4 k w.1 11 (w.2.2.2.2.1 m) (w.2.2.2.2.2 m) := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  rcases hpair m with ⟨hF₁, _⟩ | ⟨_, h₁, h₂, _, _, _, _, _, hC⟩
  · exfalso
    simp only [activePairSlots, mem_filter, mem_univ, true_and] at hm
    obtain ⟨h, hh⟩ := hm
    have : h ∈ (∅ : Finset (Fin q)) := hF₁ ▸ hh
    exact notMem_empty h this
  · exact hC

theorem kind_facts (c : Paired.ChainHistory.Kind) :
    0 ≤ Paired.ChainHistory.targetMass c ∧
      0 ≤ ((Paired.ChainHistory.tightEdge c : ℕ) : ℚ) * 5 / 9984 ∧
      Paired.ChainHistory.targetMass c + 6 * (((Paired.ChainHistory.tightEdge c : ℕ) : ℚ) * 5 / 9984) ≤ 1 := by
  cases c <;> norm_num [Paired.ChainHistory.targetMass, Paired.ChainHistory.tightEdge]

theorem kind_pending : Paired.ChainHistory.kind 11 Paired.Status.pending = Paired.ChainHistory.Kind.free := rfl

def liftA (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : ℚ :=
  Paired.ChainHistory.targetMass (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus)

def liftP (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : ℚ :=
  ((Paired.ChainHistory.tightEdge (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) : ℕ) : ℚ) * 5 / 9984

def allQ (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : ℚ :=
  if ∃ m, w.2.2.1 h = SlotModeV2.pairFst m then 5 / 9984 else rowQ k w h

theorem slotMass_nonneg (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
    0 ≤ slotMass k w h := by
  simp only [slotMass]
  split_ifs <;> first | exact NNRat.coe_nonneg _ | positivity

theorem slotMass_fst (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) (m : Fin 4)
    (hm : w.2.2.1 h = SlotModeV2.pairFst m) :
    slotMass k w h = 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
  simp [slotMass, hm, SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4, SlotModeV2.pairFst]

theorem slotMass_snd (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) (m : Fin 4)
    (hm : w.2.2.1 h = SlotModeV2.pairSnd m) : slotMass k w h = 2 ^ 40 := by
  simp [slotMass, hm, SlotModeV2.history, SlotModeV2.quiet, SlotModeV2.pinned4, SlotModeV2.pairFst,
    SlotModeV2.pairSnd]

theorem rowA_nonhist (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q)
    (hh : w.2.2.1 h ≠ SlotModeV2.history) : rowA k w h = 0 := by
  simp [rowA, hh]

theorem rowA_le (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
    rowA k w h ≤ liftA k w h := by
  by_cases hh : w.2.2.1 h = SlotModeV2.history
  · simp [rowA, liftA, hh]
  · rw [rowA_nonhist k w h hh]
    exact (kind_facts _).1

theorem rowA_nn (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : 0 ≤ rowA k w h := by
  by_cases hh : w.2.2.1 h = SlotModeV2.history
  · simp only [rowA, hh, if_true]
    exact (kind_facts _).1
  · rw [rowA_nonhist k w h hh]

theorem allQ_nn (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) : 0 ≤ allQ k w h := by
  unfold allQ rowQ
  split_ifs <;> first | positivity | (norm_num; done)

theorem allQ_le (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (h : Fin q) : allQ k w h ≤ liftP k w h := by
  by_cases hh : w.2.2.1 h = SlotModeV2.history
  · have hnp : ¬ ∃ m, w.2.2.1 h = SlotModeV2.pairFst m := by
      rintro ⟨m, hm⟩
      rw [hh] at hm
      simp [SlotModeV2.history, SlotModeV2.pairFst] at hm
    simp [allQ, rowQ, liftP, hh, SlotModeV2.history, SlotModeV2.pairFst]
    have h0 : (0 : ℚ) ≤ ((Paired.ChainHistory.tightEdge
      (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  · have hp := pending_of_nonhistory k w hw h hh
    have e : liftP k w h = 5 / 9984 := by
      simp [liftP, hp, kind_pending, Paired.ChainHistory.tightEdge]
    rw [e]
    unfold allQ rowQ
    split_ifs <;> norm_num

theorem allQ_single (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q)
    (hh : h ∈ singleSlots k w) : allQ k w h = rowQ k w h := by
  have h1 := (mem_filter.mp hh).2.1
  unfold allQ
  rw [if_neg]
  rintro ⟨m, hm⟩
  exact h1 m hm

theorem witness_fill_le (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (hq : 0 < q) (F : (Fin q → Site) → ℚ)
    (hFl : FlatFn ((fromRoute (Reentry.coreWord k w.1)).site 44) F) :
    ∑ x ∈ witnessSupport k w, F (sitesOf (Reentry.routeOf k) x) ≤
      (∏ h, slotMass k w h) * ∑ e : Fin q → Site,
        (∏ h, fill ((fromRoute (Reentry.coreWord k w.1)).site 44) (liftA k w h) (liftP k w h) (e h)) * F e := by
  obtain ⟨h1, h2, hm1, hm2, hfa, hsa⟩ := pair_slots_of_valid hq w hw
  have hM : ∀ h ∈ singleSlots k w, ((w.2.2.2.1 h).card : ℚ) ≤ slotMass k w h :=
    fun h hh => (single_rows k w hw h hh).1
  have hb : ∀ h ∈ singleSlots k w,
      Bounds ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (distribution (Reentry.routeOf k) (w.2.2.2.1 h) (slotMass k w h)
          ((fromRoute (Reentry.coreWord k w.1)).site 44)) (rowA k w h) (rowQ k w h) :=
    fun h hh => (single_rows k w hw h hh).2
  have hP : ∀ m ∈ activePairSlots w, PairOK (Reentry.routeOf k)
      ((fromRoute (Reentry.coreWord k w.1)).site 44) w.2.2.2.2.1 w.2.2.2.2.2
      (fun _ => (2 : ℚ) ^ 40) (fun _ => 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44)
      (fun _ => 0) (fun _ => 1 / 2048) (fun _ => 0) (fun _ => 5 / 9984) m :=
    fun m hm => pairOK_coupled k w.1 w.2.2.2.2.1 w.2.2.2.2.2 m (coupled_of_active k w hw m hm)
  have hsup := support_group_le k w h1 h2 hm1 hm2 hfa hsa (slotMass k w) (rowA k w) (rowQ k w)
    (fun _ => (2 : ℚ) ^ 40) (fun _ => 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44)
    (fun _ => 0) (fun _ => 1 / 2048) (fun _ => 0) (fun _ => 5 / 9984) F hFl hM hb hP
  have hall := group_all (Reentry.routeOf k) ((fromRoute (Reentry.coreWord k w.1)).site 44)
    (singleSlots k w) w.2.2.2.1 (slotMass k w) (rowA k w) (rowQ k w) (activePairSlots w) h1 h2
    w.2.2.2.2.1 w.2.2.2.2.2 (fun _ => (2 : ℚ) ^ 40)
    (fun _ => 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44)
    (fun _ => 0) (fun _ => 1 / 2048) (fun _ => 0) (fun _ => 5 / 9984) F
    (slotMass k w) (rowA k w) (allQ k w)
    (fun h hh => ⟨rfl, rfl, allQ_single k w h hh⟩)
    (fun m hm => ⟨slotMass_fst k w _ m (hm1 m hm),
      rowA_nonhist k w _ (by rw [hm1 m hm]; simp [SlotModeV2.history, SlotModeV2.pairFst]),
      by simp [allQ, hm1 m hm]⟩)
    (fun m hm => ⟨slotMass_snd k w _ m (hm2 m hm),
      rowA_nonhist k w _ (by rw [hm2 m hm]; simp [SlotModeV2.history, SlotModeV2.pairSnd]),
      by
        have hnp : ¬ ∃ m', w.2.2.1 (h2 m) = SlotModeV2.pairFst m' := by
          rintro ⟨m', hm'⟩
          rw [hm2 m hm] at hm'
          simp [SlotModeV2.pairSnd, SlotModeV2.pairFst] at hm'
        simp [allQ, hnp, rowQ, hm2 m hm, SlotModeV2.history, SlotModeV2.quiet,
          SlotModeV2.pairSnd, SlotModeV2.pairFst]⟩)
    (by
      intro h
      rcases hmd : w.2.2.1 h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩
      · left
        exact mem_filter.mpr ⟨mem_univ h, fun m' => by simp [hmd, SlotModeV2.pairFst],
          fun m' => by simp [hmd, SlotModeV2.pairSnd]⟩
      · left
        exact mem_filter.mpr ⟨mem_univ h, fun m' => by simp [hmd, SlotModeV2.pairFst],
          fun m' => by simp [hmd, SlotModeV2.pairSnd]⟩
      · left
        exact mem_filter.mpr ⟨mem_univ h, fun m' => by simp [hmd, SlotModeV2.pairFst],
          fun m' => by simp [hmd, SlotModeV2.pairSnd]⟩
      · right; left
        exact ⟨m, (hfa h m hmd).1, (hfa h m hmd).2⟩
      · right; right
        exact ⟨m, (hsa h m hmd).1, (hsa h m hmd).2⟩)
    (by
      intro m hm m' hm' he
      have a := hm1 m hm
      have b := hm1 m' hm'
      rw [he] at a
      have := a.symm.trans b
      simpa [SlotModeV2.pairFst] using this)
    (by
      intro m hm m' hm' he
      have a := hm2 m hm
      have b := hm2 m' hm'
      rw [he] at a
      have := a.symm.trans b
      simpa [SlotModeV2.pairSnd] using this)
    (by
      intro m hm j hj he
      have := (mem_filter.mp hj).2.1 m
      rw [← he] at this
      exact this (hm1 m hm))
    (by
      intro m hm j hj he
      have := (mem_filter.mp hj).2.2 m
      rw [← he] at this
      exact this (hm2 m hm))
    (by
      intro m hm m' hm' he
      have a := hm1 m hm
      have b := hm2 m' hm'
      rw [he] at a
      have := a.symm.trans b
      simp [SlotModeV2.pairFst, SlotModeV2.pairSnd] at this)
  have hlift := group_lift ((fromRoute (Reentry.coreWord k w.1)).site 44) F hFl (slotMass k w)
    (rowA k w) (allQ k w) (liftA k w) (liftP k w) (slotMass_nonneg k w)
    (fun h s' => fill_nonneg _ _ _ (rowA_nn k w h) (allQ_nn k w h) (by
      have h1' := rowA_le k w h
      have h2' := allQ_le k w hw h
      have h3' := (kind_facts (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus)).2.2
      unfold liftA liftP at *
      linarith) s')
    (fun h => (kind_facts _).1) (fun h => (kind_facts _).2.1)
    (fun h => (kind_facts _).2.2) (rowA_le k w) (allQ_le k w hw)
  refine hsup.trans ?_
  rw [hall]
  refine hlift.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_mul_distrib]
  ring

theorem targetMass_eq_one_iff (c : Paired.ChainHistory.Kind) :
    Paired.ChainHistory.targetMass c = 1 ↔ c = Paired.ChainHistory.Kind.center := by
  cases c <;> simp [Paired.ChainHistory.targetMass]

theorem lift_one_iff (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
    liftA k w h = 1 ↔
      Paired.ChainHistory.kind 11 (w.2.1 h).toStatus = Paired.ChainHistory.Kind.center :=
  targetMass_eq_one_iff _

theorem lift_side (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
    6 * liftP k w h = PhysicalRanks.sideP (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) := by
  unfold liftP PhysicalRanks.sideP
  ring

theorem lift_hsl (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
    (liftA k w h = 1 ∧ liftP k w h = 0) ∨
      (liftA k w h = 0 ∧ liftP k w h = 6 * liftP k w h / 6 ∧ 0 ≤ 6 * liftP k w h ∧
        6 * liftP k w h ≤ 1) := by
  unfold liftA liftP
  generalize Paired.ChainHistory.kind 11 (w.2.1 h).toStatus = c
  cases c <;> norm_num [Paired.ChainHistory.targetMass, Paired.ChainHistory.tightEdge]

theorem witness_fill_le_zero (k : Fin 3) (w : WitnessV2 k 0 11) (F : (Fin 0 → Site) → ℚ)
    (hFl : FlatFn ((fromRoute (Reentry.coreWord k w.1)).site 44) F) :
    ∑ x ∈ witnessSupport k w, F (sitesOf (Reentry.routeOf k) x) ≤
      (∏ h, slotMass k w h) * ∑ e : Fin 0 → Site,
        (∏ h, fill ((fromRoute (Reentry.coreWord k w.1)).site 44) (liftA k w h) (liftP k w h) (e h)) *
          F e := by
  have hsub : ∀ x : Fin 0 → Reentry.Core k,
      sitesOf (Reentry.routeOf k) x = (fun h => h.elim0) := fun x => Subsingleton.elim _ _
  calc ∑ x ∈ witnessSupport k w, F (sitesOf (Reentry.routeOf k) x)
      ≤ ∑ x : Fin 0 → Reentry.Core k, F (sitesOf (Reentry.routeOf k) x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hFl.nn _)
    _ = F (fun h => h.elim0) := by
        rw [Fintype.sum_unique]
        exact congrArg F (hsub _)
    _ = _ := by
        simp [Fintype.sum_unique]
        exact congrArg F (Subsingleton.elim _ _)

theorem hGV2_of_bank (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (hk8 : ∀ s, Supported q 11 s → s.k ≤ min q 8)
    (hbank : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
        CellCommon.guardDen q s ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      ∀ w : WitnessV2 k q 11, validWitnessV2 k q 11 s w →
        (2 : ℚ) ^ 40 * rho ^ witnessNPend w *
          (∑ a ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun c =>
            Moment.fee (laneTheta q s.k r)
              ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c))) ≤
          (witnessDen k w : ℚ) * G s r := by
  intro s hs r hr w hw
  have hwv := hw
  have hθ := laneTheta_nonneg q s.k r
  set θ := laneTheta q s.k r with hθdef
  set c0 := (fromRoute (Reentry.coreWord k w.1)).site 44 with hc0
  have hsum : ∑ a ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun c =>
      Moment.fee θ ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c)) =
      ∑ a ∈ witnessSupport k w, guardFeeFn θ c0 (sitesOf (Reentry.routeOf k) a) :=
    sum_congr rfl fun a _ => guardFee_eq θ (Reentry.routeOf k ∘ a) (Reentry.coreWord k w.1)
  have hflat := guardFee_flat (H := Fin q) hθ c0
  have hfill : ∑ a ∈ witnessSupport k w, guardFeeFn θ c0 (sitesOf (Reentry.routeOf k) a) ≤
      (∏ h, slotMass k w h) * ∑ e : Fin q → Site,
        (∏ h, fill c0 (liftA k w h) (liftP k w h) (e h)) * guardFeeFn θ c0 e := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      exact witness_fill_le_zero k w _ hflat
    · exact witness_fill_le k w hwv hq _ hflat
  have hbr := bridge_run c0 (liftA k w) (liftP k w) (fun h => 6 * liftP k w h) hθ
    (fun h => lift_hsl k w h)
  -- the kind of each slot and its counts
  set κ : Fin q → Paired.ChainHistory.Kind := fun h => Paired.ChainHistory.kind 11 (w.2.1 h).toStatus
    with hκ
  obtain ⟨hst, _, _⟩ := hw
  have hk : s.k = Paired.ChainHistory.population κ Paired.ChainHistory.Kind.center := by
    rw [← hst]; rfl
  have hx : s.x = Paired.ChainHistory.population κ Paired.ChainHistory.Kind.one := by
    rw [← hst]; rfl
  have hy : s.y = Paired.ChainHistory.population κ Paired.ChainHistory.Kind.two := by
    rw [← hst]; rfl
  have hh : s.h = Paired.ChainHistory.population κ Paired.ChainHistory.Kind.fresh := by
    rw [← hst]; rfl
  have hw' : s.w = Paired.ChainHistory.population κ Paired.ChainHistory.Kind.older := by
    rw [← hst]; rfl
  have htot := population_total κ
  rw [Fintype.card_fin] at htot
  have hfree : Paired.ChainHistory.population κ Paired.ChainHistory.Kind.free =
      q - s.k - s.x - s.y - s.h - s.w := by
    rw [hk, hx, hy, hh, hw']
    omega
  have hcard : Fintype.card {h : Fin q // liftA k w h = 1} = s.k := by
    rw [Fintype.card_subtype, hk]
    unfold Paired.ChainHistory.population
    exact congrArg card (filter_congr fun h _ => lift_one_iff k w h)
  have hlist : Saturate.run (fun t => cellGuardFee (Fintype.card {h : Fin q // liftA k w h = 1}) t θ)
      (((univ : Finset {h : Fin q // ¬ liftA k w h = 1}).toList).map fun s' => 6 * liftP k w s'.1) 0 =
      Saturate.run (fun t => cellGuardFee s.k t θ)
        (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0 := by
    rw [hcard]
    have e1 : (fun s' : {h : Fin q // ¬ liftA k w h = 1} => 6 * liftP k w s'.1) =
        fun s' => sideP (κ s'.1) := funext fun s' => lift_side k w s'.1
    rw [e1]
    have hkk := run_kind_pred (fun t => cellGuardFee s.k t θ) κ (fun h => ¬ liftA k w h = 1)
      (fun h => by rw [lift_one_iff])
    refine (Eq.trans ?_ hkk).trans ?_
    · first | rfl | (convert rfl) | (congr 2; exact Subsingleton.elim _ _)
    · rw [← hh, ← hw', hfree]
  have hM0 : (0 : ℚ) ≤ ∏ h, slotMass k w h := prod_nonneg fun h _ => slotMass_nonneg k w h
  have hrho : (0 : ℚ) ≤ rho ^ witnessNPend w := by
    unfold rho; positivity
  have hden := rho_pow_slotMass_prod w (pairShape_of_valid hwv)
  have hS : ∑ a ∈ witnessSupport k w, guardFeeFn θ c0 (sitesOf (Reentry.routeOf k) a) ≤
      (∏ h, slotMass k w h) * Saturate.run (fun t => cellGuardFee s.k t θ)
        (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0 :=
    hfill.trans (mul_le_mul_of_nonneg_left (hbr.trans (le_of_eq hlist)) hM0)
  have hgr := CellCommon.guardRun q s r (hk8 s hs) hr (by omega)
  rw [hsum]
  calc (2 : ℚ) ^ 40 * rho ^ witnessNPend w *
        ∑ a ∈ witnessSupport k w, guardFeeFn θ c0 (sitesOf (Reentry.routeOf k) a)
      ≤ (2 : ℚ) ^ 40 * rho ^ witnessNPend w * ((∏ h, slotMass k w h) *
        Saturate.run (fun t => cellGuardFee s.k t θ)
          (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (rho ^ witnessNPend w * ∏ h, slotMass k w h) * ((2 : ℚ) ^ 40 *
        Saturate.run (fun t => cellGuardFee s.k t θ)
          (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0) := by ring
    _ = (witnessDen k w : ℚ) * ((2 : ℚ) ^ 40 *
        Saturate.run (fun t => cellGuardFee s.k t θ)
          (probs (rates s.h s.w (q - s.k - s.x - s.y - s.h - s.w))) 0) := by rw [hden]
    _ ≤ (witnessDen k w : ℚ) * G s r :=
        mul_le_mul_of_nonneg_left (hgr.trans (hbank s hs r hr)) (NNRat.coe_nonneg _)

end
end Uniform2754.ChainDetailed.Product
