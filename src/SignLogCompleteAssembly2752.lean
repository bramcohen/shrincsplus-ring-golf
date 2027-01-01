import Uniform2752FinalAssembly2752
import SignLogOwnerComplete2752
import SignLogCapSubmission2752
import Top2752KeygenTieFull
import SignAverageMoment
import CompressionBudgetCases

/-!
# Installed signer completeness wired into `Reader.transfer` and `ShrincsGolf.Certificate`

Wires `Alias29.U2752.installedCompleteOfPhysicalOwners` (`SignLogOwnerComplete2752`) into:

1. `ReaderCharge.Log.retained_transfer` and the `transfer` field of `ReaderCharge.Log.ReaderInputs`
   (including the explicit `scope a extra` query domain discharging `domain`, `sites`, `complete`,
   and `covers` simultaneously, census 7.9.1.1–7.9.1.4); and
2. `ShrincsGolf.Certificate images2752 502029` (census 7.9.2.1–7.9.2.5), combining
   `images2752_admission`, `installedCompleteOfPhysicalOwners`, `KeygenTie.moment_2752`,
   `Verifier.LayerBudget.limits_proved` at `502029` cycles, `images2752_security_of_inputs`,
   and `LogCap.evidence_termination KeygenTie.keyEvidence`.
-/
set_option autoImplicit false

namespace Alias29.U2752

theorem installed_completeness : images2752.Completeness :=
  installedCompleteOfPhysicalOwners

theorem SignerLog.sub_completeness : SignerLog.sub.Completeness := by
  rw [SignerLog.sub_eq]
  exact installedCompleteOfPhysicalOwners

end Alias29.U2752

/-! ## `Reader.transfer` with `SignerLog.sub.Completeness` discharged -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable request)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (footprint machinePrograms)
open _root_.Uniform2752.Machine.Retained (installed)

/-- `retained_transfer` with `complete : SignerLog.sub.Completeness` supplied by
`Alias29.U2752.SignerLog.sub_completeness`. -/
theorem installed_retained_transfer (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (σ : ShrincsGolf.SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp ShrincsGolf.World Bool) ⊆ D) :
    logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * installed SignerLog.sub a Q D σ sites :=
  retained_transfer a Q D domain σ sites SignerLog.sub_completeness covers

/-- Discharges `ReaderInputs.transfer` from any installed-trial upper bound `grid`. -/
theorem reader_transfer_of_installed (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (σ : ShrincsGolf.SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp ShrincsGolf.World Bool) ⊆ D)
    {Ω : Type} [Fintype Ω] (X : PairValues Ω)
    (grid : installed SignerLog.sub a Q D σ sites ≤ castQ (gridMean X)) :
    logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) :=
  (installed_retained_transfer a Q D domain σ sites covers).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl grid))

def installationSeed (sk : ShrincsGolf.SecretKey) : BitVec 128 :=
  BitVec.ofNat 128 (sk.toNat / 2^128)

theorem installationSeed_ok (sk : ShrincsGolf.SecretKey) :
    (installationSeed sk).toNat = sk.toNat / 2^128 := by
  have h := sk.isLt
  have bound : sk.toNat / 2^128 < 2^128 := by omega
  exact Nat.mod_eq_of_lt bound

def honestSites (sk : ShrincsGolf.SecretKey) : Finset ShrincsGolf.Query :=
  footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) : OracleComp ShrincsGolf.World Bool)

def scope (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) : Finset ShrincsGolf.Query :=
  (logDomain a ∪ extra) ∪ univ.biUnion (fun sk : ShrincsGolf.SecretKey =>
    honestSites sk ∪ univ.image (request (installationSeed sk)))

theorem scope_log (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) : logDomain a ⊆ scope a extra := by
  intro q h
  exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))

theorem scope_extra (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) : extra ⊆ scope a extra := by
  intro q h
  exact mem_union.mpr (.inl (mem_union.mpr (.inr h)))

theorem scope_honest (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) (sk : ShrincsGolf.SecretKey) :
    honestSites sk ⊆ scope a extra := by
  intro q h
  unfold scope
  rw [mem_union, mem_biUnion]
  exact .inr ⟨sk, mem_univ sk, mem_union.mpr (.inl h)⟩

theorem scope_request (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) (sk : ShrincsGolf.SecretKey)
    (b : _root_.Alias29.U2754.Images.Address) :
    request (installationSeed sk) b ∈ scope a extra := by
  unfold scope
  rw [mem_union, mem_biUnion]
  exact .inr ⟨sk, mem_univ sk, mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ b)))⟩

/-- `retained_transfer` on `D := scope a extra` with `domain`, `sites`, `complete`, and `covers`
all discharged (census 7.9.1.1–7.9.1.4). -/
theorem scope_retained_transfer (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (extra : Finset ShrincsGolf.Query) :
    logWin a Q ≤ ShrincsGolf.FAILURE +
      castQ biasFactor *
        installed SignerLog.sub a Q (scope a extra) installationSeed (scope_request a extra) :=
  installed_retained_transfer a Q (scope a extra) (scope_log a extra)
    installationSeed (scope_request a extra) (scope_honest a extra)

/-- `ReaderInputs.transfer` on `D := scope a extra` from the installed-grid bound. -/
theorem scope_reader_transfer (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (extra : Finset ShrincsGolf.Query) {Ω : Type} [Fintype Ω] (X : PairValues Ω)
    (grid : installed SignerLog.sub a Q (scope a extra) installationSeed
      (scope_request a extra) ≤ castQ (gridMean X)) :
    logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) :=
  reader_transfer_of_installed a Q (scope a extra) (scope_log a extra)
    installationSeed (scope_request a extra) (scope_honest a extra) X grid

#print axioms installed_retained_transfer
#print axioms reader_transfer_of_installed
#print axioms scope_retained_transfer
#print axioms scope_reader_transfer
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

/-! ## `ShrincsGolf.Certificate images2752 502029` assembly -/
namespace Alias29.U2752
open ShrincsGolf
open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P

theorem images2752_verification_cycles : images2752.VerificationCycles 502029 :=
  (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1

theorem images2752_verification_cycle_limit :
    502029 ≤ images2752.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).2.1

theorem images2752_verification_compression_limit : images2752.VerificationCompressionLimit :=
  (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).2.2.1

theorem images2752_termination_of_sign
    (sign_local : ∀ h (x : ShrincsGolf.Input SignerLog.sub.sizes .sign),
      LogCap.Local SignerLog.sub h x) :
    images2752.Termination := by
  rw [← SignerLog.sub_eq]
  exact LogCap.evidence_termination KeygenTie.keyEvidence sign_local

theorem images2752_compressionBudgets_of_sign
    (sign_moment : ∀ sk, images2752.budgetMoment sk .sign BUDGET_SIGN ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER) :
    images2752.CompressionBudgets :=
  images2752.compressionBudgets_iff.mpr ⟨KeygenTie.moment_2752, sign_moment⟩

theorem images2752_compressionBudgets_of_average
    (sign_avg : ∀ sk : SecretKey,
      Alias29.Contest.AverageSign (fun m => images2752.run .sign (sk, m))) :
    images2752.CompressionBudgets :=
  images2752_compressionBudgets_of_sign
    (fun sk => (images2752.signMoment_le_direct sk).trans (sign_avg sk).direct)

/-- Complete `ShrincsGolf.Certificate images2752 502029` with `admission`, `completeness`,
keygen compression budget, all three verifier fields (`502029`), and keygen+verifier termination
wired unconditionally, parameterized by the remaining security inputs (`R`, `low`, `high`) and
the W12 signing compression-budget and signing termination inputs. -/
theorem images2752_certificate_of_inputs
    (R : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (low : Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.LowInputs)
    (high : LargePort.HeavyInputs)
    (sign_moment : ∀ sk, images2752.budgetMoment sk .sign BUDGET_SIGN ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER)
    (sign_local : ∀ h (x : ShrincsGolf.Input SignerLog.sub.sizes .sign),
      LogCap.Local SignerLog.sub h x) :
    ShrincsGolf.Certificate images2752 502029 where
  admission := images2752_admission
  completeness := installedCompleteOfPhysicalOwners
  compressionBudgets := images2752_compressionBudgets_of_sign sign_moment
  verificationCycles := images2752_verification_cycles
  verificationCycleLimit := images2752_verification_cycle_limit
  verificationCompressionLimit := images2752_verification_compression_limit
  security := images2752_security_of_inputs R low high
  termination := images2752_termination_of_sign sign_local

/-- Variant accepting `AverageSign` directly (census 7.9.2.2.2). -/
theorem images2752_certificate_of_average
    (R : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (low : Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.LowInputs)
    (high : LargePort.HeavyInputs)
    (sign_avg : ∀ sk : SecretKey,
      Alias29.Contest.AverageSign (fun m => images2752.run .sign (sk, m)))
    (sign_local : ∀ h (x : ShrincsGolf.Input SignerLog.sub.sizes .sign),
      LogCap.Local SignerLog.sub h x) :
    ShrincsGolf.Certificate images2752 502029 :=
  images2752_certificate_of_inputs R low high
    (fun sk => (images2752.signMoment_le_direct sk).trans (sign_avg sk).direct) sign_local

#print axioms installed_completeness
#print axioms SignerLog.sub_completeness
#print axioms images2752_certificate_of_inputs
#print axioms images2752_certificate_of_average
end Alias29.U2752
