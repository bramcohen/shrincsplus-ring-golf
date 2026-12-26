import Uniform2752FinalPCstDefs

/-! Statement and proofs; built by the lead before landing.

Superseded: `hcard` below is stated for every walk and is false off core walks, so
`cstPhys_term` is vacuous as stated. Cite `cstPhys_term'` in Uniform2752FinalPModelTermCore instead.

New module (no old counterpart; A40 7.2 check at `j = 11`): the terminal clause `Model.term` of
`CstPhys k q`, general in `k : Fin 3` and `q : ℕ`.
Statement first: `cstPhys_term`: for every `s` with `Supported q 11 s` and every `r ≤ 48`,
`CstPhys k q 11 s r ≤ G s r`.
Hypotheses: `hG0` (`G` is nonnegative on the supported terminal states, status (a));
`hG` (the guard table: for every ticket tuple `a` and core `z`,
`2^40 * rho^(slack q s + s.h) * (guardLaw (Fin q)).ev (fun c => Moment.fee (laneTheta q s.k r)
((guardData (routeOf k ∘ a)).g (coreWord k z) c)) ≤ G s r`, status (c): the guard block of `G`);
`hcard` (a `Paired.History` set at block 11 has at most its least history mass many elements,
status (c): the counting bound for the least `Sparse` mass).
The hypotheses are jointly satisfiable: take `G s r` large (the right side of `hG` is a finite
supremum over `a` and `z`) and `hcard` is the pigeonhole bound on the classes of equal
directions.
Proved here, unconditionally: `suffixScoreAt_eleven_coe` (at `j = 11` the suffix is empty, so
the score is the guard expectation), `kEnd_eq_k` (the final count of a valid witness is `s.k`,
`finalSize`, Alias29ContactsGuardTerms 61), `fullFrom_eleven_iff`
(Alias29ContactsGuardTerms 77), `laneTheta_eq`.
The sheet's `M.term` is `cstPhys_term`. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact Paired.ChainHistory
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem kind_eq_center_iff (b : ℕ) (g : Paired.Status) : kind b g = .center ↔ g = .centered := by
  cases g with
  | centered => simp [kind]
  | pending => simp [kind]
  | released a i rad m =>
    simp only [kind, ageKind]
    split_ifs <;> simp

theorem live_iff_centered (g : Paired.Status) : g.live = true ↔ g = .centered := by
  cases g <;> simp [Paired.Status.live]

theorem statusToMix_k {H : Type} [Fintype H] [DecidableEq H] (j : ℕ) (g : H → Paired.Status) :
    (statusToMix j g).k = (univ.filter fun h => g h = .centered).card := by
  have e : (statusToMix j g).k = (univ.filter fun h => kind j (g h) = .center).card := rfl
  rw [e]
  exact congrArg card (filter_congr fun h _ => kind_eq_center_iff j (g h))

theorem count_end_eq {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44) :
    (Reentry.paths p).count ((fromRoute v).cursor 44) =
      (univ.filter fun h => (p h).site 44 = (fromRoute v).site 44).card := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun h _ => if_congr Iff.rfl rfl rfl

theorem fullFrom_eleven_iff {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44) :
    Reentry.fullFrom p (fromRoute v) 11 ↔
      (Reentry.paths p).count ((fromRoute v).cursor 44) ≠ 0 := by
  rw [count_end_eq, ← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h 44 (by norm_num) le_rfl
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · rintro ⟨j, hj⟩ t h1 h2
    have ht : t = 44 := by omega
    subst ht
    exact ⟨j, (mem_filter.mp hj).2⟩

theorem laneTheta_eq {H : Type} [Fintype H] [DecidableEq H] (q r : ℕ) (hr : r ≤ 48)
    (p : H → Path) (w : Path) (K : ℕ) (hK : Reentry.fullFrom p w 11 ↔ K ≠ 0) :
    laneTheta q K (if Reentry.fullFrom p w 11 then cl r ((0 : ℕ) : ℤ) else 0) =
      laneTheta q K r := by
  by_cases h : K = 0
  · simp [laneTheta, h]
  · have hf := hK.mpr h
    rw [if_pos hf]
    have e : cl r ((0 : ℕ) : ℤ) = r := by
      unfold cl
      split_ifs with h0
      · exact h0.symm
      · omega
    rw [e]

theorem suffixScoreAt_eleven_coe (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k) (v : Word44)
    (r : ℕ) (hr : r ≤ 48) :
    (suffixScoreAt k a v 11 r : ℚ) =
      max 0 ((Reentry.guardLaw (Fin q)).ev fun c => Moment.fee
        (laneTheta q ((Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute v).cursor 44)) r)
        ((Reentry.guardData (Reentry.routeOf k ∘ a)).g v c)) := by
  have hno : Nonempty (Reentry.Strip (Fin q)) := ⟨fun _ _ => ⟨0, (Paths.limits _).1⟩⟩
  have hm : ∀ y : Reentry.Strip (Fin q), suffixMass k a v 11 y = 1 := by
    intro y; simp [suffixMass, Reentry.future, Lanes.mass]
  have ha : ∀ y : Reentry.Strip (Fin q), suffixAdded k a v 11 y = 0 := by
    intro y; simp [suffixAdded, Reentry.future, Lanes.cost]
  have hl := laneTheta_eq q r hr (Reentry.routeOf k ∘ a) (fromRoute v) _
    (fullFrom_eleven_iff (Reentry.routeOf k ∘ a) v)
  unfold suffixScoreAt
  simp only [hm, ha, one_mul, hl]
  show max 0 (Reentry.avg _) = _
  rw [Reentry.avgConst]

theorem kEnd_eq_k (k : Fin 3) (q : ℕ) (s : Mix.State)
    (w : Reentry.Core k × (Fin q → OrdStatus 11) × (Fin q → Finset (Reentry.Core k)))
    (hw : validWitness k q 11 s w) (a : Fin q → Reentry.Core k) (ha : ∀ h, a h ∈ w.2.2 h) :
    (Reentry.paths (Reentry.routeOf k ∘ a)).count ((fromRoute (Reentry.coreWord k w.1)).cursor 44)
      = s.k := by
  have hw' := hw
  simp only [validWitness] at hw'
  obtain ⟨hs, _, hH⟩ := hw'
  rw [count_end_eq, ← hs, statusToMix_k]
  refine congrArg card (filter_congr fun h _ => ?_)
  have e := (hH h).1 (a h) (ha h)
  exact e.trans (live_iff_centered _)

theorem cstPhys_term (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (hcard : ∀ (S : Finset (Reentry.Core k)) (g : Paired.Status) (w : Path),
      Paired.History (Reentry.routeOf k) Prod.fst w S 11 (minHistoryMass k 11 S g : ℚ) g →
      (S.card : ℚ≥0) ≤ minHistoryMass k 11 S g)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (hG : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → ∀ (a : Fin q → Reentry.Core k)
      (z : Reentry.Core k),
      (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (Reentry.guardLaw (Fin q)).ev (fun c => Moment.fee (laneTheta q s.k r)
          ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) c)) ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhys k q 11 s r ≤ G s r := by
  intro s hs r hr
  have hCst : CstPhys k q 11 s r = rawCstPhys k q 11 s r := by
    unfold CstPhys
    dsimp only
    split_ifs with h
    · exact absurd h.2.1 (by norm_num)
    · rfl
  rw [hCst]
  unfold rawCstPhys
  rw [if_pos ⟨le_rfl, hr⟩]
  dsimp only
  have hexp : 40 + 12 * (11 - 11) = 40 := rfl
  rw [hexp]
  have hrho : (0 : ℚ) < rho := by unfold rho; norm_num
  have hC : (0 : ℚ) < (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) :=
    mul_pos (pow_pos two_pos _) (pow_pos hrho _)
  have hGC : 0 ≤ G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h)) :=
    div_nonneg (hG0 s hs r hr) hC.le
  obtain ⟨Gnn, hGnn⟩ : ∃ g : ℚ≥0, (g : ℚ) = G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h)) :=
    ⟨⟨_, hGC⟩, rfl⟩
  have hsup : ∀ w ∈ univ.filter (validWitness k q 11 s),
      (∑ a ∈ Fintype.piFinset w.2.2, suffixScoreAt k a (Reentry.coreWord k w.1) 11 r) /
        (∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus) ≤ Gnn := by
    intro w hw
    have hv : validWitness k q 11 s w := (mem_filter.mp hw).2
    have hv' := hv
    simp only [validWitness] at hv'
    obtain ⟨_, hne, hH⟩ := hv'
    have hcardw : ∀ h, ((w.2.2 h).card : ℚ≥0) ≤ minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus :=
      fun h => hcard _ _ _ (hH h)
    have hpos : ∀ h, (0 : ℚ≥0) < ((w.2.2 h).card : ℚ≥0) :=
      fun h => Nat.cast_pos.mpr (card_pos.mpr (hne h))
    have hden : 0 < ∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus :=
      Finset.prod_pos fun h _ => lt_of_lt_of_le (hpos h) (hcardw h)
    have hscore : ∀ a ∈ Fintype.piFinset w.2.2,
        suffixScoreAt k a (Reentry.coreWord k w.1) 11 r ≤ Gnn := by
      intro a ha
      have ha' := Fintype.mem_piFinset.mp ha
      refine NNRat.coe_le_coe.mp ?_
      rw [suffixScoreAt_eleven_coe k a _ r hr, kEnd_eq_k k q s w hv a ha', hGnn]
      refine max_le hGC ?_
      rw [le_div_iff₀ hC]
      have h1 := hG s hs r hr a w.1
      calc _ = (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) * _ := mul_comm _ _
        _ ≤ G s r := h1
    refine (div_le_iff₀ hden).mpr ?_
    calc ∑ a ∈ Fintype.piFinset w.2.2, suffixScoreAt k a (Reentry.coreWord k w.1) 11 r
        ≤ ∑ a ∈ Fintype.piFinset w.2.2, Gnn := Finset.sum_le_sum hscore
      _ = ((Fintype.piFinset w.2.2).card : ℚ≥0) * Gnn := by rw [sum_const, nsmul_eq_mul]
      _ = (∏ h : Fin q, ((w.2.2 h).card : ℚ≥0)) * Gnn := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ (∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus) * Gnn :=
          mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod (fun _ _ => by positivity) fun h _ => hcardw h) (by positivity)
      _ = Gnn * ∏ h : Fin q, minHistoryMass k 11 (w.2.2 h) (w.2.1 h).toStatus := mul_comm _ _
  have hle := NNRat.coe_le_coe.mpr (Finset.sup_le hsup)
  rw [hGnn] at hle
  calc (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) * _
      ≤ (2 : ℚ) ^ 40 * rho ^ (slack q s + s.h) *
        (G s r / ((2 : ℚ) ^ 40 * rho ^ (slack q s + s.h))) :=
        mul_le_mul_of_nonneg_left hle hC.le
    _ = G s r := by field_simp

#print axioms cstPhys_term
#print axioms kEnd_eq_k
#print axioms suffixScoreAt_eleven_coe
end
end Uniform2754.ChainDetailed.Product
