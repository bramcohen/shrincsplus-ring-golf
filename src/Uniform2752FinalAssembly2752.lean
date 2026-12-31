import SecurityClose2752
import LowBalance2752
import Uniform2752RetainAssembly
import Uniform2752LargeRetained
import Uniform2752ReaderLogRecord
import Uniform2752ReaderLogAssembly
import Uniform2752KeygenPrefix

/-!
# Final assembly of `images2752.Security`

See docs/reduction/FinalAssembly2752.md. Every proved producer is composed here, and each remaining
input is one field of one of three structures:

* `ReaderInputs a Q` (14 inputs, census 1.1.1): the 13 premises of `physicalReader` (`domain`,
  `ft`, `fs`, `fb`, `fo`, `rows`, `T`, `rep`, `hu`, `full`, `panels`, `bounds`, `transfer`) and the
  record `factors`. The other fields (`D`, `Ut`, …, `η`, `K`, `κ`) are the data they range over.
* `LowInputs` (4 inputs, census 6.1 to 6.3): `rows`, `terminal`, `joint`, `late`.
* `HeavyInputs` (4 inputs, census 3.1 to 3.4): the premises of `LargePort.heavy_of_retained`.

As an input is proved, its field is filled by that lemma and leaves the structure.

`hkg` is `KeygenFloor.hkg` and the image identity is `SignerLog.sub_eq`. `late` is proved by
`lateSum2752` (Uniform2752LatePort), but that module reaches 290 private-only modules, so it
stays an input until they are ported.
-/
set_option autoImplicit false

/-! ## hH1 -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section

/-- The four retained probability estimates of `heavy_of_retained` (census 3.1 to 3.4). -/
structure HeavyInputs : Prop where
  sweepRetained : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * (sweepCharge k (i+1) + prob (i+1) (fun a r =>
      Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k (i+1)) a r)) ≤ sweepTicks k (i+1)
  firstRetained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (fun a r =>
      deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) +
        spillS (Event.width k) (i+1)) ≤ firstPrice k (i+1)
  middleRetained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
      deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) ≤ midPrice k (i+1)
  finalDate : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j

theorem HeavyInputs.hH1 (g : HeavyInputs) : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavy_of_retained g.sweepRetained g.firstRetained g.middleRetained g.finalDate

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort

/-! ## hM1 inputs -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open scoped Classical
noncomputable section

/-- The low-bill inputs: the two premises of `retainOfCommon` (census 6.1.1, 6.1.2 to 6.1.4)
the joint tick bound (census 6.2) and the late cap (census 6.3, proved by `lateSum2752`). -/
structure LowInputs : Prop where
  rows : CommonPairRows
  terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6
  joint : 2^20 * _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.totalCost
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.exactRows
      ≤ 2530580843
  late : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.lateSum ≤ 1144

theorem LowInputs.retain (g : LowInputs) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommon g.rows g.terminal

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

/-! ## R -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)

/-- The premises of `physicalReader` for one adversary and call bound (census 1.1.1.3 to
1.1.1.14), plus the record factors that `LogReader.ofRecord` needs (census 1.1.1.10). -/
structure ReaderInputs (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) : Type 1 where
  D : Finset ShrincsGolf.Query
  Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))
  Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))
  Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))
  Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)
  /-- 1.1.1.3 -/
  domain : logDomain a ⊆ D
  /-- 1.1.1.5 to 1.1.1.7 -/
  ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3
  fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2
  fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1
  /-- 1.1.1.8 -/
  fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x
  /-- 1.1.1.9 -/
  rows : RowsPremise D Ut Us Ub Uo
  /-- 1.1.1.11 -/
  Z : Type
  [fZ : Fintype Z]
  T : Tags (RawTable × Experiment.Seed D) Z
  rep : T.Represents (avgKeys nu (Experiment.original D))
  hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)
  full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < T.mass k → T.live k
  /-- 1.1.1.12 -/
  I : Type
  panels : T.B → PhysicalTag SignerLog.sub.sizes I
  /-- 1.1.1.13 -/
  Ω : Type
  [fΩ : Fintype Ω]
  [nΩ : Nonempty Ω]
  Usable : Ω → Prop
  X : PairValues Ω
  fee : PairValues Ω
  η : Ω → Fin (2^128) → Fin (2^128) → Prop
  bounds : ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q
    (slots T a Q panels b₀) hu Usable X fee η
  /-- 1.1.1.14 -/
  transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)
  /-- 1.1.1.10 -/
  K : Type
  κ : ShrincsGolf.SecretKey → K
  factors : RowFactors (D := D) κ Ut Us Ub Uo

attribute [instance] ReaderInputs.fZ ReaderInputs.fΩ ReaderInputs.nΩ

variable {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}

def ReaderInputs.logReader (g : ReaderInputs a Q) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127) :
    LogReader a Q :=
  physicalReader (a := a) (Q := Q) (D := g.D) (Ut := g.Ut) (Us := g.Us) (Ub := g.Ub)
    (Uo := g.Uo) (low := low) (hi := hi) (domain := g.domain) (ft := g.ft) (fs := g.fs)
    (fb := g.fb) (fo := g.fo) (rows := g.rows) (T := g.T) (rep := g.rep) (hu := g.hu)
    (full := g.full) (panels := g.panels) (bounds := g.bounds) (transfer := g.transfer)

def ReaderInputs.reader (g : ReaderInputs a Q) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127) :
    Reader2752 a Q :=
  LogReader.ofRecord (g.logReader low hi) g.κ g.factors SignerLog.sub_eq.symm

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

/-! ## Assembly -/
namespace Alias29.U2752
open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Ordinary2754.Triple.Repair.Lag.Physical

theorem hM1_of_inputs
    (g : Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.LowInputs) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  images2752_low_bill_of_bands g.retain g.joint g.late

/-- `images2752.Security` from the three input structures: 14 reader inputs for each admissible
adversary and call bound, 4 low-bill inputs and 4 heavy estimates (22 in all). -/
theorem images2752_security_of_inputs
    (R : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (low : Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.LowInputs)
    (high : LargePort.HeavyInputs) :
    images2752.Security :=
  images2752_security (fun a Q lo hi => (Classical.choice (R a Q lo hi)).reader lo hi)
    (hM1_of_inputs low) high.hH1 KeygenFloor.hkg

#print axioms LargePort.HeavyInputs.hH1
#print axioms hM1_of_inputs
#print axioms images2752_security_of_inputs
end Alias29.U2752
