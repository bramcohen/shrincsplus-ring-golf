import ReaderPosteriorCount2752
import Uniform2752NonceInstalledPosterior
import Uniform2752NoncePinnedReads
import Uniform2752NonceWinnerSpec
import Uniform2752NonceSixBill
import ReaderInstalledSuffixBill2752

/-! Reader adapters for CertificateInputs2752. Let the spec determine the
paid-call family so that no second choice of base or input is made here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

variable {a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
    {lo : 380724 ≤ Q} {hi : Q - 2 ≤ 2^127}

/-- R.13.4.4 supplies the issued field for the very same back table as R.13.5. -/
theorem certificate_issued {input sel proj S} (spec : ConcreteDirectSpec a Q lo hi input sel proj S) :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) := spec.h_issued

#print axioms certificate_issued
/-- The installed direct specification, including the same input, selector,
projection and population used to form the panel bounds. -/
abbrev CertificateDirectInput := ConcreteDirectSpec

/-- R.13.ASM for every panel in the installed projection. -/
def certificate_bounds {input sel proj S} (spec : CertificateDirectInput a Q lo hi input sel proj S) :=
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  fun b₀ => (boundsOpenOfInputs (remainingReaderHypotheses_of_spec spec) b₀).bounds

#print axioms certificate_bounds

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)

/-- R.14.ASM for exactly the score used in certificate_bounds. -/
theorem certificate_transfer_of_spec {input sel proj S} (_spec : ConcreteDirectSpec a Q lo hi input sel proj S) :
    letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) := by
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  exact S.transfer

#print axioms certificate_transfer_of_spec

open Uniform2754.Compiler.Tape.ReaderService (Entry Lookup Bid)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins FibTab)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752)

/-- Requirements indexed only by information visible to the desk. The raw
source and the predicates must be fixed before choosing the projection. -/
structure VisibleRequirements (Source B : Type) where
  carry : Source → B → Carry point2752
  coins : Source → B → Coins
  pk : Source → B → PublicKey
  back : Source → B → BitVec 256
  selector : Source → B → FibTab
  opening : Source → Prop
  payload : Source → B → List (Entry images2752.sizes) → Message → Lookup →
    Option (Signature images2752.sizes) → Prop
  word : Source → B → List (Entry images2752.sizes) → Query → Option (BitVec 256) → Prop
  feasible : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop
  balance : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop
  marked : Source → B → List (Entry images2752.sizes) → Query → Bid → Prop

/-- Choose a single desk per tag from common visible-history witnesses.
The conclusion records alignment with the same source, including balance and marks. -/
theorem installed_source_and_projection {Source B : Type} (v : VisibleRequirements Source B)
    (s : Source)
    -- R.12.1
    (key_tree_opening_id : v.opening s)
    -- R.12.2
    (pw_consistency : (∀ b es m o, ∃ y, v.payload s b es m o y) ∧
      (∀ b es q, ∃ w, v.word s b es q w))
    -- R.12.3
    (action_feasibility : ∀ b es q, ∃ bid, v.feasible s b es q bid)
    -- R.12.4
    (balance_condition : ∀ b es q bid, v.feasible s b es q bid → v.balance s b es q bid)
    -- R.12.5
    (mark_coverage : ∀ b es q bid, v.feasible s b es q bid → v.marked s b es q bid) :
    ∃ proj : TagLeafProjection B, v.opening s ∧ ∀ b,
      proj.carry b = v.carry s b ∧ proj.coins b = v.coins s b ∧ proj.pk b = v.pk s b ∧
      (proj.desk b).back = v.back s b ∧ (proj.desk b).selector = v.selector s b ∧
      (∀ es m o, v.payload s b es m o ((proj.desk b).payload es m o)) ∧
      (∀ es q, v.word s b es q ((proj.desk b).partialWord es q)) ∧
      (∀ pg adv n g u, Uniform2754.Compiler.Tape.ReaderService.Priced (proj.desk b).quote →
        let original := (proj.leaf b).paidTag pg adv n
        let promoted := (proj.leaf b).sixLeaf.paidTag pg adv n
        original.rateSum g u ≤ promoted.rateSum g u ∧
          (original.marked g u ↔ promoted.marked g u)) ∧
      ∀ es q, let bid := (proj.desk b).bid es q;
              v.feasible s b es q bid ∧ v.balance s b es q bid ∧ v.marked s b es q bid := by
  let proj : TagLeafProjection B := ⟨v.carry s, v.coins s, v.pk s, fun b =>
    ⟨v.back s b, v.selector s b,
      fun es m o => Classical.choose (pw_consistency.1 b es m o),
      fun es q => Classical.choose (pw_consistency.2 b es q),
      fun es q => Classical.choose (action_feasibility b es q)⟩⟩
  refine ⟨proj, key_tree_opening_id, fun b => ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact fun es m o => Classical.choose_spec (pw_consistency.1 b es m o)
  · exact fun es q => Classical.choose_spec (pw_consistency.2 b es q)
  · exact fun pg adv n g u h => (proj.leaf b).sixComparison pg adv n g u h
  · intro es q
    have h := Classical.choose_spec (action_feasibility b es q)
    exact ⟨h, balance_condition b es q _ h, mark_coverage b es q _ h⟩

#print axioms installed_source_and_projection

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

open Uniform2752.Reader.ConcreteKernel

/-- Match freshness with the permutation for each fixed raw ticket. -/
theorem certificate_same_by_raw {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {kernel : RawTable → Tables (domain a Q) → X → ℚ} (dk : DecodedKernel kernel)
    (seed : X → Y) (shift : RawTable → Y → Equiv.Perm (Tables (domain a Q)))
    (marginal : ∀ raw h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec raw h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card Y)
    (b : PosteriorBase a) (l : Bool) :
    let T := (tg a Q input sel).T
    let D := domain a Q
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      oldEligible (F a Q input) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      decide (usable (Uniform2752.Reuse.Mask.LogRows.decisions (bank a Q) (C a Q input)
        (shift e.2.1.1 (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1))) = l} := by
  let good := fun h => decide (usable
    (Uniform2752.Reuse.Mask.LogRows.decisions (bank a Q) (C a Q input) h))
  have old := forward_old_base_card (domain a Q) (bank a Q) (C a Q input) sel a (Fin dk.N) b l
  simp only [Fintype.card_fin] at old
  exact old.trans (fresh_decoded_base_card_by_raw (tg a Q input sel).T a (domain a Q)
    dk seed shift good marginal b l).symm

/-- R.13.2.2. Supply same' for the paid base and the shifted decoder. -/
theorem certificate_same {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {kernel : RawTable → Tables (domain a Q) → X → ℚ} (dk : DecodedKernel kernel)
    (seed : X → Y) (shift : Y → Equiv.Perm (Tables (domain a Q)))
    (marginal : ∀ raw h y,
      (Fintype.card {s : Fin dk.N // seed (dk.dec raw h s) = y} : ℚ) =
        (dk.N : ℚ) / Fintype.card Y)
    (b : PosteriorBase a) (l : Bool) :
    let T := (tg a Q input sel).T
    let D := domain a Q
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      oldEligible (F a Q input) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) // rowBase T a D (Fin dk.N) e = b ∧
      decide (usable (Uniform2752.Reuse.Mask.LogRows.decisions (bank a Q) (C a Q input)
        (shift (seed (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2)) e.2.2.1))) = l} :=
  certificate_same_by_raw (input := input) (sel := sel) dk seed (fun _ => shift) marginal b l

#print axioms certificate_same_by_raw
#print axioms certificate_same

/-- The paid freshness field for the installed posterior, using the seed
decoded at the row's original table. -/
def installedFresh
    (e : Rows (tg a Q input sel).T a (domain a Q)
      (Fin (InstalledPosterior.decoded a Q input).N)) : Bool :=
  let dk := InstalledPosterior.decoded a Q input
  decide (usable (InstalledPosterior.rowDecisions a Q input e.2.1.1 e.2.2.1
    (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1))

/-- The per-base count for the exact decoder and freshness field above. -/
theorem installedFresh_same (b : PosteriorBase a) (l : Bool) :
    let T := (tg a Q input sel).T
    let D := domain a Q
    let R := Fin (InstalledPosterior.decoded a Q input).N
    Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧
      oldEligible (F a Q input) T a D R e = l} =
    Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧
      installedFresh (input := input) (sel := sel) e = l} :=
  certificate_same_by_raw (input := input) (sel := sel)
    (InstalledPosterior.decoded a Q input) Prod.fst (InstalledPosterior.normalizedShift a Q)
    (InstalledPosterior.seed_count a Q input) b l

#print axioms installedFresh
#print axioms installedFresh_same

variable
    (f : OwnerInputs (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; pinnedBase input S.d f = S.d)

/-- Transfer on the winner population built from layer-six reads. -/
theorem certificate_transfer :
    let V := S.winnerSpec (pinnedReads f) ordered
    letI : Nonempty (V.P.space (Q - 6)) := V.neSpace
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (V.B.score a Q)) := by
  let V := S.winnerSpec (pinnedReads f) ordered
  letI : Nonempty (V.P.space (Q - 6)) := V.neSpace
  exact V.transfer

#print axioms certificate_transfer
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
