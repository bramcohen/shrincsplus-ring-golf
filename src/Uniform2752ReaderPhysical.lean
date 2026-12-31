import Uniform2752ReaderAssembly
import Uniform2752ReaderClock

/-! Reader construction with concrete timed services. The remaining
inputs include the paired path bound, source test, and joint transfer. The inactive key mass is charged just once. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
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
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)

variable {K Z I : Type} [Fintype Z] [DecidableEq K] {keys : ProbComp K}
    (F : K → Failures) (T : Tags K Z)

/-- There is a valid input to reuse at the absent tag. -/
theorem active_exists (rep : T.Represents keys)
    (hu : ∀ k, T.live k → usable (F k))
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (law : Laws keys F) :
    Nonempty T.B := by
  by_contra h
  have empty : (univ : Finset T.B) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun b _ => h ⟨b⟩)
  have ht := tag_total F T rep hu full
  rw [empty, sum_empty] at ht
  exact (sub_pos.mpr (lt_of_le_of_lt (lost_small F T rep law)
    (by decide +kernel : (1:ℚ)/2^160 < 1))).ne ht

variable (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ)
    (P : T.B → PhysicalTag images2752.sizes I)

def slots (b₀ : T.B) : Option T.B → Slot (Q-2)
  | none => ⟨(P b₀).v, (P b₀).quiet, none⟩
  | some b => (P b).slot (machinePrograms images2752) a (Q-2)

variable (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def physicalReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (domain : runDomain2752 a ⊆ D)
    {K : Type} (κ : ShrincsGolf.SecretKey → K) (fact : RowFactors (D := D) κ Ut Us Ub Uo)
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
    (panels : T.B → PhysicalTag images2752.sizes I)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (bounds : ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q
      (slots T a Q panels b₀) hu Usable X fee η)
    (transfer : win a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)) :
    Reader2752 a Q := by
  let f := productFail (L2752 D) (W2752 Ut Us Ub Uo)
  let b₀ := Classical.choice (active_exists f T rep hu full
    (law_of_facts Ut Us Ub Uo ft fs fb fo))
  exact preparedReader a Q D Ut Us Ub Uo low hi domain κ fact ft fs fb fo rows T rep hu full
    (slots T a Q panels b₀) rfl (fun b => (panels b).paid (machinePrograms images2752) a (Q-2))
    (bounds b₀) transfer

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
