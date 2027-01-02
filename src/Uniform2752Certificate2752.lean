import SignLogOwnerComplete2752
import VerifierLimits2752
import Uniform2752FinalAssembly2752
import SignAdaptiveMoment2752
import SignLogCapTotalTermination2752
import Uniform2752LatePort
import Uniform2752HeavyInputs2752

/-! Conditional CERT.ASM. See docs/reduction/CertificateInputs2752.md.
The separate namespace keeps the earlier Assembly2752Limits theorem available. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 10000

namespace Uniform2752Certificate2752
open Alias29.U2752 ShrincsGolf
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Ordinary2754.Triple.Repair.Lag.Physical
open Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open scoped BigOperators

/-- CERT.ASM at the advertised cycle count. Each premise is still a gap. -/
theorem images2752_certificate
    -- CERT.3.2.ASM
    (price : ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16)
    -- CERT.7.ASM reader input, split by the wrapper below
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    -- L.1.ASM
    (common : CommonPairRows)
    -- L.2.ASM
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6)
    -- L.3.ASM
    (joint : 2^20 * totalCost exactRows ≤ 2530580843)
    -- CERT.8.2.ASM
    (walk : ∀ h x, LogCap.Reserve.WalkAtTop h x) :
    ShrincsGolf.Certificate images2752 502029 where
  admission := images2752_admission
  completeness := images2752_complete_capped
  compressionBudgets := images2752_compressionBudgets price
  verificationCycles := (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1
  verificationCycleLimit := (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).2.1
  verificationCompressionLimit := (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).2.2.1
  security := images2752_security_of_inputs reader
    ⟨common, terminal, joint, lateSum2752⟩ LargePort.heavyInputs_closed
  termination := LogCap.Reserve.termination_of_walk KeygenTie.keyEvidence walk

#print axioms images2752_certificate
end Uniform2752Certificate2752

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical BigOperators
noncomputable section
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

/-- Only admissible pairs require reader witnesses. -/
structure ReaderRequest where
  a : ShrincsGolf.Adversary images2752.sizes
  Q : ℕ
  low : 380724 ≤ Q
  high : Q - 2 ≤ 2^127

/-- Data shared by the reader leaves, without their proof obligations. -/
structure CertificateData where
  D : Finset ShrincsGolf.Query
  Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))
  Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))
  Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))
  Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)
  K : Type
  κ : ShrincsGolf.SecretKey → K
  Z : Type
  [fZ : Fintype Z]
  I : Type
  Ω : Type
  [fΩ : Fintype Ω]
  [nΩ : Nonempty Ω]
  Usable : Ω → Prop
  X : PairValues Ω
  fee : PairValues Ω
  η : Ω → Fin (2^128) → Fin (2^128) → Prop

attribute [local instance] CertificateData.fZ CertificateData.fΩ CertificateData.nΩ

/-- Explicit reader leaves for CERT.ASM. Each application uses one shared data set. -/
theorem reader_of_certificate_leaves
    (d : ReaderRequest → CertificateData)
    -- R.1
    (r01_domain : ∀ r : ReaderRequest, logDomain r.a ⊆ (d r).D)
    -- R.2
    (r02_ft : ∀ r ρ sk t x, UpperFacts ((d r).Ut ρ sk) t x 3)
    -- R.3
    (r03_fs : ∀ r ρ sk s x, UpperFacts ((d r).Us ρ sk) s x 2)
    -- R.4
    (r04_fb : ∀ r ρ sk b x, UpperFacts ((d r).Ub ρ sk) b x 1)
    -- R.5
    (r05_fo : ∀ r ρ sk p x, OwnerFacts ((d r).Uo ρ sk) p x)
    -- R.6
    (r06_rows : ∀ r, RowsPremise (d r).D (d r).Ut (d r).Us (d r).Ub (d r).Uo)
    -- R.7
    (r07_factors : ∀ r, RowFactors (D := (d r).D) (d r).κ (d r).Ut (d r).Us (d r).Ub (d r).Uo)
    -- R.8
    (r08_tags : ∀ r, Tags (RawTable × Experiment.Seed (d r).D) (d r).Z)
    -- R.9
    (r09_rep : ∀ r, (r08_tags r).Represents (avgKeys nu (Experiment.original (d r).D)))
    -- R.10
    (r10_hu : ∀ r k, (r08_tags r).live k →
      usable (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo) k))
    -- R.11
    (r11_full : ∀ r k,
      usable (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo) k) →
      0 < (r08_tags r).mass k → (r08_tags r).live k)
    -- R.12.ASM
    (r12_panels : ∀ r, (r08_tags r).B → PhysicalTag SignerLog.sub.sizes (d r).I)
    -- R.13.ASM
    (r13_bounds : ∀ r b₀, GridBounds
      (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo))
      (r08_tags r) r.Q (slots (r08_tags r) r.a r.Q (r12_panels r) b₀) (r10_hu r)
      (d r).Usable (d r).X (d r).fee (d r).η)
    -- R.14.ASM
    (r14_transfer : ∀ r : ReaderRequest, logWin r.a r.Q ≤
      ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (d r).X))
    : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderInputs a Q) := by
  intro a Q lo hi
  let r : ReaderRequest := ⟨a, Q, lo, hi⟩
  exact ⟨{
    D := (d r).D
    Ut := (d r).Ut
    Us := (d r).Us
    Ub := (d r).Ub
    Uo := (d r).Uo
    domain := r01_domain r
    ft := r02_ft r
    fs := r03_fs r
    fb := r04_fb r
    fo := r05_fo r
    rows := r06_rows r
    Z := (d r).Z
    T := r08_tags r
    rep := r09_rep r
    hu := r10_hu r
    full := r11_full r
    I := (d r).I
    panels := r12_panels r
    Ω := (d r).Ω
    Usable := (d r).Usable
    X := (d r).X
    fee := (d r).fee
    η := (d r).η
    bounds := r13_bounds r
    transfer := r14_transfer r
    K := (d r).K
    κ := (d r).κ
    factors := r07_factors r }⟩

#print axioms reader_of_certificate_leaves

theorem certificate_of_leaves
    (d : ReaderRequest → CertificateData)
    -- R.1
    (r01_domain : ∀ r : ReaderRequest, logDomain r.a ⊆ (d r).D)
    -- R.2
    (r02_ft : ∀ r ρ sk t x, UpperFacts ((d r).Ut ρ sk) t x 3)
    -- R.3
    (r03_fs : ∀ r ρ sk s x, UpperFacts ((d r).Us ρ sk) s x 2)
    -- R.4
    (r04_fb : ∀ r ρ sk b x, UpperFacts ((d r).Ub ρ sk) b x 1)
    -- R.5
    (r05_fo : ∀ r ρ sk p x, OwnerFacts ((d r).Uo ρ sk) p x)
    -- R.6
    (r06_rows : ∀ r, RowsPremise (d r).D (d r).Ut (d r).Us (d r).Ub (d r).Uo)
    -- R.7
    (r07_factors : ∀ r, RowFactors (D := (d r).D) (d r).κ (d r).Ut (d r).Us (d r).Ub (d r).Uo)
    -- R.8
    (r08_tags : ∀ r, Tags (RawTable × Experiment.Seed (d r).D) (d r).Z)
    -- R.9
    (r09_rep : ∀ r, (r08_tags r).Represents (avgKeys nu (Experiment.original (d r).D)))
    -- R.10
    (r10_hu : ∀ r k, (r08_tags r).live k →
      usable (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo) k))
    -- R.11
    (r11_full : ∀ r k,
      usable (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo) k) →
      0 < (r08_tags r).mass k → (r08_tags r).live k)
    -- R.12.ASM
    (r12_panels : ∀ r, (r08_tags r).B → PhysicalTag SignerLog.sub.sizes (d r).I)
    -- R.13.ASM
    (r13_bounds : ∀ r b₀, GridBounds
      (productFail (L2752 (d r).D) (W2752 (d r).Ut (d r).Us (d r).Ub (d r).Uo))
      (r08_tags r) r.Q (slots (r08_tags r) r.a r.Q (r12_panels r) b₀) (r10_hu r)
      (d r).Usable (d r).X (d r).fee (d r).η)
    -- R.14.ASM
    (r14_transfer : ∀ r : ReaderRequest, logWin r.a r.Q ≤
      ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean (d r).X))
    -- CERT.3.2.ASM
    (price : ∀ sk : ShrincsGolf.SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16)
    -- L.1.ASM
    (common : CommonPairRows)
    -- L.2.ASM
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6)
    -- L.3.ASM
    (joint : 2^20 * _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843)
    -- CERT.8.2.ASM
    (walk : ∀ h x, LogCap.Reserve.WalkAtTop h x) :
    ∃ C, ShrincsGolf.Certificate images2752 C := by
  refine ⟨502029, Uniform2752Certificate2752.images2752_certificate price ?_ common terminal joint walk⟩
  exact reader_of_certificate_leaves d
    r01_domain r02_ft r03_fs r04_fb r05_fo r06_rows r07_factors r08_tags r09_rep r10_hu r11_full r12_panels r13_bounds r14_transfer

#print axioms certificate_of_leaves
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
