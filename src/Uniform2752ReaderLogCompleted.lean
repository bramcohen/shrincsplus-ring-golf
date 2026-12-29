import Uniform2752ReaderLogDestination

/-! Assemble the failure-log reader from the single-pair placement,
the local physical tests, the joint law and the path bound. The source
and destination use the same completion product and the same debit. -/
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


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Uniform2752.Machine (ReaderBase ReaderSample readerBaseDraw readerInitial readerIndicator
  installBase readerKey installedWin_permuted lossAndSign)
open _root_.Uniform2752.Machine.Completion (Copies Halves Places PreservesInstalled destination_grid)
open _root_.Alias29.Contest (footprint)
open _root_.Alias29.U2754.Images (request)
open ShrincsGolf (SecretKey World HashSpec withRandomOracle)
open _root_.Uniform2752.Machine (sourceReplica)
open _root_.Uniform2752.Machine.Completion (expose onePair src completed_count source_apply)
namespace Cmp

variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
variable (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def completedReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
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
    {I : Type} (P : T.B → PhysicalTag SignerLog.sub.sizes I)
    (σ : SecretKey → BitVec 128) (lost : SecretKey → OracleComp HashSpec Bool)
    {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    (C : E × Halves → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ w j, C (w,j) → ReaderBase D)
    (y : ∀ w j, C (w,j) → ReaderSample D)
    (h : Places C x (readerBaseDraw SignerLog.sub a D))
    (law : PreservesInstalled C x
      (fun j => installBase D σ (sites a D domain σ) (readerKey j.1 j.2)) y)
    (coverLost : ∀ sk, footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D)
    (covers : ∀ sk m, footprint (liftM (lossAndSign SignerLog.sub lost sk m) :
      OracleComp World _) ⊆ D)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ 717 / 2^142)
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2.output = none |
      withRandomOracle (lossAndSign SignerLog.sub lost sk m)] ≤ 1 / 2^395)
    (keep : E → Prop)
    (stable : ∀ w j c, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo)
      (expose D j (x w j c))) ↔ keep w)
    (fee : ∀ w j, C (w,j) → ℚ) (η : ∀ w j, C (w,j) → Prop)
    (tag : ∀ w j, C (w,j) → Option T.B) (obs : ∀ w j, C (w,j) → ReaderAtom (Q-2))
    (nn : ∀ w j c, 0 ≤ fee w j c + ind (η w j c))
    (off : ∀ w j c, ¬ keep w → fee w j c + ind (η w j c) = 0)
    (present : ∀ w j c, keep w → tag w j c ≠ none)
    (proposal : T.B → Proposal (enlarged SignerLog.sub.sizes) I)
    (cls : ∀ b, (P b).cls = fun _ => proposal b)
    (checks : ∀ b₀ b w j c, keep w → tag w j c = some b →
      (P b).WalkTest (machinePrograms SignerLog.sub) a
        (gameAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q P b₀) hu b) (obs w j c) (proposal b)
        (η w j c) (fee w j c))
    (joint : ∀ b₀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → ∀ b y,
      castQ (onePair C (fun w j c =>
        expose D j (x w j c) = k ∧ tag w j c = some b ∧ obs w j c = y)) ≤
        castQ (if T.tagKey b = k then T.w b else 0) *
        Pr[= y | atomLaw (Q-2) (gameAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q P b₀) hu b)
          (optionsAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q P b₀) b)])
    (path :
      (∑ ω, ∑ l, ∑ u, destination a Q D lost C y ω l u) ≤
        (Fintype.card {ω : Copies C // ¬ keep ω.1} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ l, ∑ u, (liftPair C fee ω l u + ind (liftPair C η ω l u))) +
        ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) *
          (1/2^1500 + 3115008 * 2^40 * floorQ *
            lostMass (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T) +
        ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) * (6 * (Q-6 : ℕ) * floorQ^2)) :
    LogReader a Q := by
  let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
  let j₀ : Halves := (0,0)
  let r := sourceReplica SignerLog.sub a D
    (_root_.Uniform2752.Machine.Completion.base C x h j₀)
  have count := completed_count SignerLog.sub a D C x h j₀ F keep stable T rep
  refine physicalReader a Q D Ut Us Ub Uo low hi domain ft fs fb fo rows T rep hu full P
    (Usable := fun ω : Copies C => keep ω.1) (fee := liftPair C fee) (η := liftPair C η)
    (X := destination a Q D lost C y) ?_
    (transfer a Q D domain σ lost C x y h law coverLost covers key tail)
  intro b₀
  refine ⟨count, ?_, path⟩
  exact completed_source C r (src C x h j₀) F T a Q P b₀ hu
    (fun w j c => expose D j (x w j c)) keep fee η tag obs low rep full
    (law_of_facts Ut Us Ub Uo ft fs fb fo) (source_apply SignerLog.sub a D C x h j₀)
    stable nn off present proposal cls (checks b₀) (joint b₀) count

end Cmp
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
