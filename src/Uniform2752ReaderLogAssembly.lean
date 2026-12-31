import Uniform2752ReaderLog
import Uniform2752ReaderPhysical
import Uniform2752ReaderRetained

/-! Construct both comparison and top from the same tag values, using
the installed failure-log program for every active service. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open _root_.Uniform2752.Machine.Retained (installed retained_win)
open _root_.Alias29.Contest (footprint)
open _root_.Alias29.U2754.Images (request)

theorem retained_transfer (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (σ : ShrincsGolf.SecretKey → BitVec 128) (sites : ∀ sk j, request (σ sk) j ∈ D)
    (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp ShrincsGolf.World Bool) ⊆ D) :
    logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * installed SignerLog.sub a Q D σ sites := by
  rw [failure_floor]
  exact retained_win SignerLog.sub a Q D σ sites ((log_domain_sub a).trans domain) complete covers

section
variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def preparedReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : logDomain a ⊆ D)
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x)
    (rows : RowsPremise D Ut Us Ub Uo)
    {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
    (rep : T.Represents (avgKeys nu (Experiment.original D)))
    (hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
        0 < T.mass k → T.live k)
    (z : Option T.B → Slot (Q-2)) (idle : (z none).service = none)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (b : GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu Usable X fee η)
    (transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    LogReader a Q where
  Dm := D
  hDm := domain
  Ut := Ut
  Us := Us
  Ub := Ub
  Uo := Uo
  ft := ft
  fs := fs
  fb := fb
  fo := fo
  rows := rows
  Msg := ShrincsGolf.Message
  C := Option T.B × Uniform2754.Compiler.Tape (Q-2)
  coin k := paired (T.xi k) (Q-2)
  v _ i := (z i.1).input
  adv _ i := (z i.1).player i.2
  amount := T.amount (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (tagValue (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu)
  cmp := prepared_comparison (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu idle
  top := grid_top (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q z hu rep full
    (law_of_facts Ut Us Ub Uo ft fs fb fo) low hi paid b (by rw [← failure_floor]; exact transfer)

end

variable {K Z I : Type} [Fintype Z] [DecidableEq K] (T : Tags K Z)
variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (P : T.B → PhysicalTag SignerLog.sub.sizes I)

def slots (b₀ : T.B) : Option T.B → Slot (Q-2)
  | none => ⟨(P b₀).v, (P b₀).quiet, none⟩
  | some b => (P b).slot (machinePrograms SignerLog.sub) a (Q-2)

variable (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def physicalReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : logDomain a ⊆ D)
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x)
    (rows : RowsPremise D Ut Us Ub Uo)
    {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
    (rep : T.Represents (avgKeys nu (Experiment.original D)))
    (hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k))
    (full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
        0 < T.mass k → T.live k)
    (panels : T.B → PhysicalTag SignerLog.sub.sizes I)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (bounds : ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q
      (slots T a Q panels b₀) hu Usable X fee η)
    (transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    LogReader a Q := by
  let f := productFail (L2752 D) (W2752 Ut Us Ub Uo)
  let b₀ := Classical.choice (active_exists f T rep hu full
    (law_of_facts Ut Us Ub Uo ft fs fb fo))
  exact preparedReader a Q D Ut Us Ub Uo low hi domain ft fs fb fo rows T rep hu full
    (slots T a Q panels b₀) rfl (fun b => (panels b).paid (machinePrograms SignerLog.sub) a (Q-2))
    (bounds b₀) transfer

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
