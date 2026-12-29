import Uniform2752ReaderPayment
import Uniform2752ReaderLogCompleted

/-! Select the concrete routed desk for each active failure-log tag.
Its charge is computed from one local observation. Inactive copies
have no fee or event even if their dummy observation happens to hit. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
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

structure RoutedLeaf where
  leaf : ReaderLeaf
  route : ReaderService.Route SignerLog.sub.sizes

namespace RoutedLeaf

def proposedBy (p : RoutedLeaf) :=
  seedBid (p.leaf.desk.withActions p.route.quote).quote

def active (p : RoutedLeaf) : PhysicalTag SignerLog.sub.sizes Empty :=
  {p.leaf.physical with cls := fun _ => p.proposedBy}

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    (F : K → Failures) (T : Tags K Z) (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (L : T.B → RoutedLeaf) (hu : ∀ k, T.live k → usable (F k))

def assigned (b : T.B) := (L b).active

def game (b : T.B) := gameAt F T Q (slots T a Q (assigned T L) b) hu b

def atTag (u : ReaderAtom (Q-2)) (b : T.B) : Payment :=
  (L b).active.payment (machinePrograms SignerLog.sub) a
    (game F T a Q L hu b) u (L b).route (L b).leaf.desk

def pay (keep : Prop) (tag : Option T.B) (u : ReaderAtom (Q-2)) :=
  Payment.selected keep tag (atTag F T a Q L hu u)

theorem checks (b₀ b : T.B) (u : ReaderAtom (Q-2)) {keep : Prop} (h : keep)
    {tag : Option T.B} (hit : tag = some b) :
    let y := pay F T a Q L hu keep tag u
    (assigned T L b).WalkTest (machinePrograms SignerLog.sub) a
      (gameAt F T Q (slots T a Q (assigned T L) b₀) hu b) u
      (L b).proposedBy y.event y.fee := by
  dsimp only [pay]
  rw [Payment.on_tag h hit]
  exact (L b).active.payment_checked (machinePrograms SignerLog.sub) a
    (game F T a Q L hu b) u (L b).route (L b).leaf.desk

end RoutedLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

/-! A completed reader for routed leaves. The single-pair joint
histogram and path statements refer directly to the physical slots.
Their fee, event, cumulative budget and projection caps are internal. -/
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
open RoutedLeaf

variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
variable (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))

def routedReader (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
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
    (L : T.B → RoutedLeaf)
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
    (tag : ∀ w j, C (w,j) → Option T.B) (obs : ∀ w j, C (w,j) → ReaderAtom (Q-2))
    (present : ∀ w j c, keep w → tag w j c ≠ none)
    (joint : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → ∀ b y,
      castQ (onePair C (fun w j c =>
        expose D j (x w j c) = k ∧ tag w j c = some b ∧ obs w j c = y)) ≤
        castQ (if T.tagKey b = k then T.w b else 0) *
        Pr[= y | atomLaw (Q-2) (gameAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q (assigned T L) b) hu b)
          (optionsAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q (slots T a Q (assigned T L) b) b)])
    (path :
      let paymentAt := fun w j c => RoutedLeaf.pay (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T a Q L hu
        (keep w) (tag w j c) (obs w j c)
      (∑ ω, ∑ l, ∑ u, destination a Q D lost C y ω l u) ≤
        (Fintype.card {ω : Copies C // ¬ keep ω.1} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ l, ∑ u, ((liftPair C paymentAt ω l u).fee + ind (liftPair C paymentAt ω l u).event)) +
        ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) *
          (1/2^1500 + 3115008 * 2^40 * floorQ *
            lostMass (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T) +
        ((Fintype.card (Copies C) : ℚ) * (2^128 * 2^128)) * (6 * (Q-6 : ℕ) * floorQ^2)) :
    LogReader a Q := by
  let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
  let paymentAt := fun w j c => RoutedLeaf.pay F T a Q L hu (keep w) (tag w j c) (obs w j c)
  refine completedReader a Q D Ut Us Ub Uo low hi domain ft fs fb fo rows T rep hu full
    (assigned T L) σ lost C x y h law coverLost covers key tail keep stable
    (fun w j c => (paymentAt w j c).fee) (fun w j c => (paymentAt w j c).event) tag obs
    (fun w j c => (paymentAt w j c).nn) ?_ present (fun b => (L b).proposedBy)
    (fun _ => rfl) ?_ ?_ path
  · exact fun w j c off => Payment.off off (tag w j c) (atTag F T a Q L hu (obs w j c))
  · exact fun b₀ b w j c hk hit => RoutedLeaf.checks F T a Q L hu b₀ b (obs w j c) hk hit
  · exact fun _ k hk b v => joint k hk b v

end Cmp
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
