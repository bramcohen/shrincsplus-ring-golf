import Uniform2752InteriorPairAll75
import Uniform2752InteriorJointLedger
import Uniform2752InteriorJointTailExact

/-! # L.3.ASM (`interior_joint_bound`) and L.3 adapter for `CertificateInputs2752`

Wires the closed 75-pair numerical book certificate (`Uniform2752InteriorPairAll75`:
`pairBound_all_75`, `fast_pairBound_all_75`, `exactSum_fastJointKernel_price`), the
`M13` canonical `buildTailIn` divisibility closure (`buildTailIn_tailExact`), and
the `L.3.2` physical/live/ledger suppliers (`integrated`, `LiveChecks`, `FixedChecks`,
`LedgerTests jointLedgers`) to close the `L.3.ASM` target:
`2^20 * Physical.totalCost Physical.exactRows ≤ 2530580843`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Paths Batch Contacts.Sieve.Large
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical (totalCost exactRows)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 512
noncomputable section

/-- Closed L.3.4.1 `PairBound` witness on `fastJointKernel`. -/
theorem certificate_pairs : PairBound fastJointKernel cs75 :=
  fast_pairBound_all_75

/-- Analytic `M13` `tailExact` divisibility guard on all canonical `buildTailIn` calls
    (`b = 0` with `k = 29`, `b = 1` with `before = 18 ∧ k = 7`, `b ≥ 2` with `before = 12 ∧ k = 4`). -/
theorem buildTailIn_tailExact (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force : ℕ) :
    Uniform2752InteriorBandCore.tailExact coreK (buildTailIn k c prev R b f force) = true := by
  refine Uniform2752InteriorBandCore.Exact.exactTail coreK (buildTailIn k c prev R b f force)
    (by decide) rfl rfl rfl ?_
  unfold buildTailIn bookK bookBefore Boundary.centers
  by_cases h0 : b = 0
  · subst h0; left; decide
  · by_cases h1 : b = 1
    · subst h1; right; left; decide
    · right; right; simp [h0, h1]

/-- Live-case per-pair bound: zero-mass selected cases contribute `0 ≤ handoff * kernelCost`,
    bypassing both dead-case certificates and cross-case common-menu agreement. -/
theorem livePair {f : Kernel}
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (cert : ∀ c ∈ cases selected k (i.val + 1),
      (∃ a r, caseMass k (i.val + 1) lo i.isLt c a r ≠ 0) →
        ∃ v : Bucket (i.val + 1) → Ticket → ℕ,
          Nonempty (SourceCheck (varyingSource k (i.val + 1) lo i.isLt v) c f)) :
    W k (i.val + 1) * prob (i.val + 1) (fun a r =>
      interiorD k (i.val + 1) a r ∧ Helpers.A k (i.val + 1) a r) ≤
        handoff * exactPair f k (i.val + 1) := by
  let q := i.val + 1
  let s := caseMass k q lo i.isLt
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact caseCover lo i.isLt a r hE.1 hE.2
    · exact sum_nonneg fun c _ => casePositive lo i.isLt c a r
  rw [exactPair, mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  by_cases live : ∃ a r, s c a r ≠ 0
  · obtain ⟨v, ⟨d⟩⟩ := cert c hc live
    refine le_trans ?_ d.bound
    exact avgMono fun a => avgMono fun r => caseBound lo i.isLt v c a r
  · have hz : ∀ a r, s c a r = 0 := fun a r => by
      by_contra hne
      exact live ⟨a, r, hne⟩
    simp only [avg, hz, sum_const_zero, zero_div]
    unfold handoff kernelCost
    positivity

/-- Live-case joint bound from `LiveChecks f` and the unrounded 75-pair price sum. -/
theorem liveJoint {f : Kernel} (checks : LiveChecks f)
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * totalCost exactRows ≤ 2530580843 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => livePair k i lo (checks k _ lo i.isLt)) (exactTotal price)
  linarith only [bound]

theorem certificate_joint
    -- L.3.2
    (data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
        ∀ c ∈ cases selected k q,
          Nonempty (SourceCheck (physicalSource k q lo hi place menu) c fastJointKernel))
    -- L.3.4.1
    (pairBound_all_75 : PairBound fastJointKernel cs75) :
    2^20 * totalCost exactRows ≤ 2530580843 := by
  have bound := integrated data (exactSum_le_of_pairBound pairBound_all_75)
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℚ) ≤ 2^20)).trans (by norm_num)

/-- L.3.ASM (`interior_joint_bound`): closes `2^20 * totalCost exactRows ≤ 2530580843`
    from per-load `physicalSource` checks (`CertificateSources`) with `L.3.4.1` discharged
    unconditionally via `fast_pairBound_all_75`. -/
theorem interior_joint_bound
    (data : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ (place : Bucket q → Ticket → Placement q) (menu : Finset Arc → ℕ),
        ∀ c ∈ cases selected k q,
          Nonempty (SourceCheck (physicalSource k q lo hi place menu) c fastJointKernel)) :
    2^20 * totalCost exactRows ≤ 2530580843 :=
  certificate_joint data certificate_pairs

/-- L.3.ASM live-case route on `Dated.kernel (supplyOf jointLedgers)`, discharging `L.3.4.1`
    via `exactSum_fastJointKernel_price`. -/
theorem interior_joint_bound_of_live
    (checks : LiveChecks (Dated.kernel (supplyOf jointLedgers))) :
    2^20 * totalCost exactRows ≤ 2530580843 :=
  liveJoint checks exactSum_fastJointKernel_price

/-- L.3.ASM live-case route on `fastJointKernel`. -/
theorem interior_joint_bound_of_live_fast
    (checks : LiveChecks fastJointKernel) :
    2^20 * totalCost exactRows ≤ 2530580843 := by
  rw [fastJointKernel_eq] at checks
  exact interior_joint_bound_of_live checks

/-- L.3.ASM fixed-menu route (`FixedChecks (supplyOf jointLedgers)`). -/
theorem interior_joint_bound_of_fixed
    (checks : FixedChecks (supplyOf jointLedgers)) :
    2^20 * totalCost exactRows ≤ 2530580843 :=
  interior_joint_bound_of_live (liveOfFixed checks)

/-- L.3.ASM canonical `jointLedgers` route (`LedgerTests jointLedgers`), replacing the legacy
    `BookTests` / `bookKernel` premise of `jointOfLedgers` with `exactSum_fastJointKernel_price`. -/
theorem interior_joint_bound_of_ledgers
    (tests : LedgerTests jointLedgers) :
    2^20 * totalCost exactRows ≤ 2530580843 :=
  interior_joint_bound_of_fixed (fixedOfLedgers tests)

#print axioms certificate_pairs
#print axioms buildTailIn_tailExact
#print axioms livePair
#print axioms liveJoint
#print axioms certificate_joint
#print axioms interior_joint_bound
#print axioms interior_joint_bound_of_live
#print axioms interior_joint_bound_of_live_fast
#print axioms interior_joint_bound_of_fixed
#print axioms interior_joint_bound_of_ledgers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
