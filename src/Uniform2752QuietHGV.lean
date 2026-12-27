import Uniform2752QuietHSL
import Uniform2752QuietBridge
import Uniform2752QuietKindPred
import Uniform2752FinalPModelTermV2
import Uniform2752WitnessMass
import Uniform2752FinalPGuardBank

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the witness-averaged guard table `hGV2` of `cstPhysV2_term`, from the guard bank.
Statement first. `hGV2_of_bank`: for `k`, `q` and `G : Mix.State → ℕ → ℚ` such that every supported `s` has `s.k ≤ min q 8` and
for `r ≤ 48` the bank value `guardNumWith q (buildGuardFeeBank q) s r / guardDen q s ≤ G s r`,
every valid witness `w : WitnessV2 k q 11` of `s` satisfies the hypothesis `hGV2` of `cstPhysV2_term`:
`2^40 * rho^(witnessNPend w) * ∑ a ∈ witnessSupport k w, (guardLaw (Fin q)).ev (fun c => Moment.fee (laneTheta q s.k r)
  ((guardData (routeOf k ∘ a)).g (coreWord k w.1) c)) ≤ witnessDen k w * G s r`.
Chain: `guardFee_eq`; `witness_fill_le` (and `witness_fill_le_zero` for `q = 0`) with `F = guardFeeFn`, flat by `guardFee_flat`;
`bridge_run` at the lifted rates (`lift_hsl`); `run_kind_pred` and the kind counts of `statusToMix`; `guardRun`; `rho_pow_slotMass_prod`.
The hypotheses are jointly satisfiable (take `G s r` large; the left side is a finite sum). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section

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

#print axioms hGV2_of_bank
end
end Uniform2754.ChainDetailed.Product
