import Uniform2752QuietPending
import Uniform2752QuietPairOK
import Uniform2752QuietAllSlots
import Uniform2752WitnessSlots

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the support sum of a valid witness against the product of lifted fills at the slot masses.
Statement first. For `w : WitnessV2 k q 11` with `validWitnessV2 k q 11 s w` and `0 < q`, and `F` with `FlatFn c F` at the guard site
`c = (fromRoute (coreWord k w.1)).site 44`, put `liftA h = targetMass (kind 11 (status h))` and `liftP h = tightEdge (kind 11 (status h)) * 5 / 9984`.
`witness_fill_le`: `∑ x ∈ witnessSupport k w, F (sitesOf (routeOf k) x) ≤
  (∏ h, slotMass k w h) * ∑ e, (∏ h, fill c (liftA h) (liftP h) (e h)) * F e`.
Proof: `support_group_le` with the rows `single_rows` and `pairOK_coupled`; `group_all` with `Mh = slotMass` and the row rates
(`rowA`, and `allQ` which is `5/9984` on a first pair member and `rowQ` elsewhere), whose six index hypotheses come from `pair_slots_of_valid`
and the modes; `group_lift` to `(liftA, liftP)` (every non-history slot is pending, `pending_of_nonhistory`, so its kind is `free` and `liftP = 5/9984`);
the factor `∏ slotMass` out of the product of weights.
The hypotheses are jointly satisfiable (for example `F` constant `0`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section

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

#print axioms witness_fill_le
end
end Uniform2754.ChainDetailed.Product
