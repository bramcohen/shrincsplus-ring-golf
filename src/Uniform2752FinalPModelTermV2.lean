import Uniform2752FinalPModelTerm
import Uniform2752FinalPHistoryCardV2
import Uniform2752FinalPGuardFee

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart in the old work): the terminal clause `Model.term` of the
version-2 cost page `CstPhysV2`, from the A43 note section 2.3.
Statement first: `cstPhysV2_term`: for every `s` with `Supported q 11 s` and every `r <= 48`,
`CstPhysV2 k q Oexact 11 s r <= G s r`.
Hypotheses: `hG0` (`G` is nonnegative on the supported terminal states, status (a));
`hGV2` (the witness-averaged guard table: for every valid witness `w`,
`2^40 * rho^(witnessNPend w) * sum over a in witnessSupport w of the guard expectation
<= witnessDen w * G s r`, status (c): the guard block of `G`).
The hypotheses are jointly satisfiable: take `G s r` large (the left side of `hGV2` is a finite
sum over the witnesses of the finite carrier `WitnessV2`).
Proved here: `suffixScoreAtV2_eleven_coe` (at `j = 11` the suffix is empty, so the score is the
guard expectation), `kEndV2_eq_k` (the final count of every tuple in the support of a valid
witness is `s.k`, for all witness slot modes, including `s.k = 0`).
New lemma `fee_nonneg_of_nonneg` (`0 <= b`, `0 <= x` give `0 <= Moment.fee b x`; `Moment.nonneg` needs `0 < b`).
Change from the note: in `suffixScoreAtV2_eleven_coe` the step `blockThetaV2 = laneTheta` is split
by cases on `r = 0` and on the final count, with `fullFrom_eleven_iff`. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section

/-- [NEW] V2 analogue of `suffixScoreAt_eleven_coe` (`ModelTerm.lean:86`): at `j = 11`,
`suffixMass = 1`, `suffixEntries = 0`, `stageFactor = 1`, and `blockThetaV2 = laneTheta q k_end r`. -/
theorem suffixScoreAtV2_eleven_coe (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) (v : Word44)
    (r : ℕ) :
    (suffixScoreAtV2 k a v 11 r : ℚ) =
      max 0 ((Reentry.guardLaw (Fin q)).ev fun c => Moment.fee
        (laneTheta q ((Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute v).cursor 44)) r)
        ((Reentry.guardData (Reentry.routeOf k ∘ a)).g v c)) := by
  have hno : Nonempty (Reentry.Strip (Fin q)) := ⟨fun _ _ => ⟨0, (Paths.limits _).1⟩⟩
  have hm : ∀ y : Reentry.Strip (Fin q), suffixMass k a v 11 y = 1 := by
    intro y; simp [suffixMass, Reentry.future, Lanes.mass]
  have he : Reentry.suffixEntries k a v 11 = 0 := by
    simp [Reentry.suffixEntries]
  have hst : Reentry.stageFactor k a v 11 = 1 := by
    simp [Reentry.stageFactor]
  have hff := fullFrom_eleven_iff (Reentry.routeOf k ∘ a) v
  have hth : blockThetaV2 k q a v 11 r =
      laneTheta q ((Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute v).cursor 44)) r := by
    by_cases hr0 : r = 0
    · simp [blockThetaV2, hr0, laneTheta]
    · by_cases hk0 :
          (Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute v).cursor 44) = 0
      · have hnf : ¬ Reentry.fullFrom (Reentry.routeOf k ∘ a) (fromRoute v) 11 :=
          fun h => (hff.mp h) hk0
        simp [blockThetaV2, hr0, hnf, laneTheta, hk0]
      · have hf : Reentry.fullFrom (Reentry.routeOf k ∘ a) (fromRoute v) 11 := hff.mpr hk0
        simp [blockThetaV2, hr0, hf, he, hst]
  unfold suffixScoreAtV2
  simp only [hm, one_mul, hth]
  show max 0 (Reentry.avg _) = _
  rw [Reentry.avgConst]

/-- [NEW] V2 analogue of `kEnd_eq_k` (`ModelTerm.lean:104`), covering EVERY `Supported q 11 s`
including `s.k = 0` (`F3`): off-center clauses on `QuietHistory`, `Pinned4`, and `CoupledPair4`
ensure `(routeOf k (a h)).site 44 = w.site 44 ↔ (o h).toStatus = .centered` for all `h : Fin q`. -/
theorem kEndV2_eq_k (k : Fin 3) (q : ℕ) (s : Mix.State)
    (w : WitnessV2 k q 11) (hw : validWitnessV2 k q 11 s w)
    (a : Fin q → Reentry.Core k) (ha : a ∈ witnessSupport k w) :
    (Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute (Reentry.coreWord k w.1)).cursor 44)
      = s.k := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  have ha' : inWitnessSupport k w a := ( Finset.mem_filter.mp ha ).2
  rw [count_end_eq, ← hs, statusToMix_k]
  refine congrArg card (filter_congr fun h _ => ?_)
  rcases hmd : w.2.2.1 h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩
  · -- SlotModeV2.history
    have hS : a h ∈ w.2.2.2.1 h := ha'.1 h (by simp [SlotModeV2.isSingle, SlotModeV2.history, hmd])
    exact ((hsingle h).1 hmd).2.2.1 (a h) hS |>.trans (live_iff_centered _)
  · -- SlotModeV2.quiet
    have hS : a h ∈ w.2.2.2.1 h := ha'.1 h (by simp [SlotModeV2.isSingle, SlotModeV2.quiet, hmd])
    obtain ⟨hg, hQ⟩ := (hsingle h).2.1 hmd
    exact ⟨fun heq => ((hQ.2.2 (a h) hS).2.1 heq).elim, fun hc => by simp [hg] at hc⟩
  · -- SlotModeV2.pinned4
    have hS : a h ∈ w.2.2.2.1 h := ha'.1 h (by simp [SlotModeV2.isSingle, SlotModeV2.pinned4, hmd])
    obtain ⟨_, hg, _, hP, _⟩ := (hsingle h).2.2 hmd
    exact ⟨fun heq => ((hP.2.2 (a h) hS).2.1 heq).elim, fun hc => by simp [hg] at hc⟩
  · -- SlotModeV2.pairFst m
    have hm_act : m ∈ activePairSlots w := by
      simp only [activePairSlots, mem_filter, mem_univ, true_and]
      exact ⟨h, mem_filter.mpr ⟨mem_univ h, hmd⟩⟩
    obtain ⟨p₄, hpA, _⟩ := ha'.2 m hm_act
    rcases hpair m with ⟨hF₁, _⟩ | ⟨_, h₁, h₂, _, hF₁, _, hg₁, _, hC⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd⟩
      exact (notMem_empty h this).elim
    · have hh₁ : h = h₁ := mem_singleton.mp (hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd⟩)
      have hne := (hC.2 p₄).2.2.2.1 (a h) (hpA h hmd) |>.2.2.1
      exact ⟨fun heq => (hne heq).elim, fun hc => by rw [hh₁] at hc; simp [hg₁] at hc⟩
  · -- SlotModeV2.pairSnd m
    rcases hpair m with ⟨_, hF₂⟩ | ⟨_, h₁, h₂, _, hF₁, hF₂, _, hg₂, hC⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd⟩
      exact (notMem_empty h this).elim
    · have hm_act : m ∈ activePairSlots w := by
        simp only [activePairSlots, mem_filter, mem_univ, true_and]
        exact ⟨h₁, hF₁ ▸ mem_singleton_self h₁⟩
      obtain ⟨p₄, _, hpB⟩ := ha'.2 m hm_act
      have hh₂ : h = h₂ := mem_singleton.mp (hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd⟩)
      have hne := (hC.2 p₄).2.2.2.2 (a h) (hpB h hmd) |>.2.2.1
      exact ⟨fun heq => (hne heq).elim, fun hc => by rw [hh₂] at hc; simp [hg₂] at hc⟩

/-- `Moment.fee b x` is nonnegative for `0 <= b` and `0 <= x` (`Moment.nonneg` needs `0 < b`;
at `b = 0` the fee is `x`). -/
theorem fee_nonneg_of_nonneg {b x : ℚ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 ≤ Moment.fee b x := by
  rcases eq_or_ne b 0 with h0 | h0
  · subst h0
    unfold Moment.fee Moment.cut
    rw [mul_zero, min_eq_right hx]
    simpa using hx
  · exact Moment.nonneg (lt_of_le_of_ne hb (Ne.symm h0)) x

/-- [NEW] Terminal `Model.term` theorem for `CstPhysV2` from the mandatory witness-averaged
guard hypothesis `hGV2` (valid for ALL `Supported q 11 s`, including `s.k = 0`). -/
theorem cstPhysV2_term (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) (G : Mix.State → ℕ → ℚ)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (hGV2 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      ∀ w : WitnessV2 k q 11, validWitnessV2 k q 11 s w →
        (2 : ℚ) ^ 40 * rho ^ witnessNPend w *
          (∑ a ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun c =>
            Moment.fee (laneTheta q s.k r)
              ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c))) ≤
          (witnessDen k w : ℚ) * G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhysV2 k q Oexact 11 s r ≤ G s r := by
  intro s hs r hr
  rw [CstPhysV2_eleven]
  unfold rawCstPhysV2
  rw [if_pos ⟨le_rfl, hr⟩]
  dsimp only
  have hexp : 40 + 12 * (11 - 11) = 40 := rfl
  rw [hexp]
  obtain ⟨Gnn, hGnn⟩ : ∃ g : ℚ≥0, (g : ℚ) = G s r / (2 : ℚ) ^ 40 :=
    ⟨⟨_, div_nonneg (hG0 s hs r hr) (by positivity)⟩, rfl⟩
  have hsup : ∀ w ∈ (univ : Finset (WitnessV2 k q 11)).filter (validWitnessV2 k q 11 s),
      (rhoNN ^ witnessNPend w) *
        (∑ a ∈ witnessSupport k w, suffixScoreAtV2 k a (Reentry.coreWord k w.1) 11 r) /
        witnessDen k w ≤ Gnn := by
    intro w hw
    have hv : validWitnessV2 k q 11 s w := (mem_filter.mp hw).2
    rcases eq_or_ne (witnessDen k w) 0 with hden0 | hden0
    · simp [hden0]
    · have hden_pos : (0 : ℚ≥0) < witnessDen k w := pos_iff_ne_zero.mpr hden0
      refine (div_le_iff₀ hden_pos).mpr ?_
      refine NNRat.coe_le_coe.mp ?_
      push_cast
      rw [coe_rhoNN, hGnn]
      have hsum_eq : ∀ a ∈ witnessSupport k w,
          (suffixScoreAtV2 k a (Reentry.coreWord k w.1) 11 r : ℚ) =
            (Reentry.guardLaw (Fin q)).ev (fun c =>
              Moment.fee (laneTheta q s.k r)
                ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c)) := by
        intro a ha
        rw [suffixScoreAtV2_eleven_coe, kEndV2_eq_k k q s w hv a ha, max_eq_right]
        exact Finset.sum_nonneg fun c _ => mul_nonneg ((Reentry.guardLaw (Fin q)).pos c)
          (fee_nonneg_of_nonneg (laneTheta_nonneg q s.k r) ((Reentry.guardData _).obs _ c))
      rw [sum_congr rfl hsum_eq]
      have hbound := hGV2 s hs r hr w hv
      nlinarith [hbound]
  have hle := NNRat.coe_le_coe.mpr (Finset.sup_le hsup)
  rw [hGnn] at hle
  nlinarith [hle]
#print axioms suffixScoreAtV2_eleven_coe
#print axioms kEndV2_eq_k
#print axioms cstPhysV2_term
end
end Uniform2754.ChainDetailed.Product
