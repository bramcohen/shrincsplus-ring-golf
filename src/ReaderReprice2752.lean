import ReaderRow7Suffix2752
import Uniform2752NonceVisiblePanels
import Uniform2752NonceJointBids

/-! R.13.3. Install a single family of bids on the present reader grid.
See ReaderReprice2752.md for the population transport. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752 (images2752 legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs gridRow)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open _root_.Uniform2752.Reader.KernelMatch (matchedPerm2752 matchedPerm2752_spec oldEligible)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind rowFee ind h2_2752 h3_2752 Form gridServiceP gridDestP gridIEP key Run IGen
    StepsOff HitDQ HitUp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Machine Installed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
attribute [local irreducible] frame
namespace Reprice
variable
    {a : ShrincsGolf.Adversary signSub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))

variable (η : S.P.space (Q - 6) → Half → Half → Prop)

/-- The grid includes both halves and the full observation tape. The tag
is uniquely determined when present, so no choice of a fallback is needed. -/
abbrev Present : Type :=
  letI : Nonempty (Fin S.dk.N) := S.neFin
  {x : (ConcretePopulationSpec.tg a Q input sel).T.B ×
       ReaderCharge.PairGrid (S.P.space (Q - 6)) //
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow x.2 = some x.1}

def selectedGame (b : (ConcretePopulationSpec.tg a Q input sel).T.B) :=
  let tg := ConcretePopulationSpec.tg a Q input sel
  ReaderCharge.gameAt (ConcretePopulationSpec.F a Q input) tg.T Q
    (slots tg.T a Q (proj.panels (domain a Q) tg.T) b) tg.hu b

def obs (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :=
  letI : Nonempty (Fin S.dk.N) := S.neFin
  gridObs _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead i

def price (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  LiveFees.installedFee S.B GD i.1 i.2.1 i.2.2

def Test (r : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Fin 14) :=
  ReaderLeaf.rowTest (machinePrograms images2752) a (Q - 2) proj.leaf
    (fun x : Present S => x.val.1)
    (fun x => selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) x.val.1)
    (fun x => obs S x.val.2)
    (fun x => η x.val.2.1 x.val.2.2.1 x.val.2.2.2) r (fun x => price S x.val.2)

/-- Both direct-spec comparisons for the same projection and the same
grid point. The price uses zero on unusable copies. -/
def Covers : Prop :=
  ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
    let tg := ConcretePopulationSpec.tg a Q input sel
    let D := domain a Q
    let g := ReaderCharge.gameAt (ConcretePopulationSpec.F a Q input) tg.T Q
      (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      price S i ≤ s.rateSum g (obs S i) ∧
      (η i.1 i.2.1 i.2.2 → s.marked g (obs S i))

variable (A : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Bid)

/-- Only freshRowCount mentions the panels. Both laws in that field use
the input at a present slot, which depends only on the unchanged carry. -/
def reprice : ConcretePopulationSpec a Q input sel
    ((SignedRow.projected proj.leaf A).panels (domain a Q) _) where
  B_ker := S.B_ker
  X_ker := S.X_ker
  finB := S.finB
  finX := S.finX
  ker := S.ker
  dk := S.dk
  fresh' := S.fresh'
  same' := S.same'
  d := S.d
  projBase := S.projBase
  projBase_indep := S.projBase_indep
  live_fresh := S.live_fresh
  Q_fresh := S.Q_fresh
  physical := S.physical
  fixed := S.fixed
  allRows := S.allRows
  phys_on_A := S.phys_on_A
  ker_same := S.ker_same
  shifted_live := S.shifted_live
  hlive := S.hlive
  hmask := S.hmask
  hfix := S.hfix
  tagRow_fresh := S.tagRow_fresh
  obsHead_fresh := S.obsHead_fresh
  hdead := S.hdead
  freshRowCount := S.freshRowCount
  complete := S.complete

theorem install {r : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Fin 14}
    (ok : Test S η r) :
    ∃ bids, (∀ b, Priced ((SignedRow.projected proj.leaf bids).desk b).quote) ∧
      Covers (proj := SignedRow.projected proj.leaf bids) (reprice S bids) η := by
  obtain ⟨bids, fit, pays, marks⟩ := ReaderLeaf.sufficient_rows
    (machinePrograms images2752) a (Q - 2) proj.leaf
    (fun x : Present S => x.val.1)
    (fun x => selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) x.val.1)
    (fun x => obs S x.val.2)
    (fun x => η x.val.2.1 x.val.2.2.1 x.val.2.2.2) r (fun x => price S x.val.2) ok
  refine ⟨bids, ReaderLeaf.bid_priced proj.leaf bids fit, fun b₀ b i ht => ?_⟩
  let x : Present S := ⟨(b, i), ht⟩
  exact ⟨pays x, marks x⟩

#print axioms reprice
#print axioms install
end Reprice

/-- Choose the bids and supply the two suffix fields on the very same
winner population. The row test and nonsuffix inputs remain explicit. -/
theorem remainingReader_of_joint_rows
    {a : ShrincsGolf.Adversary signSub.sizes} {Q : ℕ}
    (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2 ^ 127)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (f : OwnerInputs (Member (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)
    (upper_basis :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      UpperBasis (PoolReadout.Basis a (Replicas V.rows Q (sites a Q))))
    (h_upper_rows :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      UpperRows V.rows Q (sites a Q) V.back (fun z => (V.readout.index z).1) upper_basis)
    (famD :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedH0 V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitDQ (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i))
    (famM :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      MiddleFibreFamily V.B (LiveFees.installedZ V.B GD))
    (famA :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedHu V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitUp (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.U ⟨ω, hu⟩) i))
    (η_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (L_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (h_fresh_some : ∀ e, (S.winnerSpec f ordered).fresh' e = true →
      ((S.winnerSpec f ordered).tagRow_fresh e).isSome = true)
    (h_η_usable : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ η_ev ω a' s')
    (r : (ConcretePopulationSpec.tg a Q input sel).T.B × ReaderLeaf.DeskKey → Fin 14)
    (test : Reprice.Test (proj := proj) (S.winnerSpec f ordered) η_ev r)
    (h_machine : ∀ (ω : {ω // (S.winnerSpec f ordered).B.usable ω}) a' s',
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let w := runTrial V.rows Q (sites a Q) V.back (trials a Q) (ω.1, a', s')
      let pg := machinePrograms images2752
      let h := gridDestP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s'
      let p := gridServiceP V.B.layer V.B.suffix ω
      let t := V.B.tree ω
      let x := V.B.labels ω
      w.Keep →
        ¬ IGen (key a' s') p t x (Q - 6) →
        (¬ ∃ j < Q - 6, gridIEP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s' j) →
        (∀ i ≤ Q - 6, real pg (key a' s') h p t i = Run p t x i) →
        ¬ (w.I ∨ L_ev ω.1 a' s') → ¬ η_ev ω.1 a' s' →
        let es := (Run p t x (Q - 6)).1.2
        ∃ (xs : List Answer) (y : Answer), ∃ m pk, ∃ (d : Decoded h m), ∃ need log g r T,
          Machine pg (key a' s') h m pk d es need log ∧
          Nonempty (Installed pg (key a' s') h m d es need point2752 xs y (η_ev ω.1 a' s') g r T))
    (UsE : Rows (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel).T
      a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) × Tables (domain a Q) × (S.winnerSpec f ordered).P.spare → Prop)
    (hUsE : ∀ e d, (S.winnerSpec f ordered).B.usable (PopGate47.tapeEquiv (S.winnerSpec f ordered).P (Q - 6) (e, d)) → UsE e)
    (hL_off : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ L_ev ω a' s')
    (Nonterm : {e // UsE e} → Half → Half → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (PairEv : {e // UsE e} → Half → Half → Fin (Q - 6) → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (hcovL : ∀ (e : {e // UsE e}) a' s' d, L_ev (PopGate47.tapeEquiv (S.winnerSpec f ordered).P (Q - 6) (e.val, d)) a' s' →
      (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin (Q - 6), v < u ∧ PairEv e a' s' v u d)
    (hntL : ∀ (e : {e // UsE e}) a' s' (i : Fin (Q - 6)),
      (∑ d : Tp (Q - 6), ind (Nonterm e a' s' i d)) ≤ floorQ ^ 2 * (Fintype.card (Tp (Q - 6)) : ℚ))
    (hpairL : ∀ (e : {e // UsE e}) a' s' (v u : Fin (Q - 6)), v < u →
      (∑ d : Tp (Q - 6), ind (PairEv e a' s' v u d)) ≤
        floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp (Q - 6)) : ℚ)) :
    ∃ bids, (∀ b, Priced ((SignedRow.projected proj.leaf bids).desk b).quote) ∧
      Nonempty (RemainingReaderHypotheses a Q input sel (SignedRow.projected proj.leaf bids)
        ((Reprice.reprice S bids).winnerSpec f ordered)) := by
  obtain ⟨bids, fit, covered⟩ := Reprice.install (proj := proj) (S.winnerSpec f ordered) η_ev test
  let V := SignedRow.projected proj.leaf bids
  let R := Reprice.reprice S bids
  have hc : Reprice.Covers (proj := V) (R.winnerSpec f ordered) η_ev := covered
  refine ⟨bids, fit, ⟨remainingReaderHypotheses_of_winner
    (proj := V) (low := low) (hi := hi) R f ordered
    upper_basis h_upper_rows famD famM famA η_ev L_ev
    (usable_tag_of_fresh_some (proj := V) (R.winnerSpec f ordered) h_fresh_some)
    (η_off_of_usable (proj := V) (R.winnerSpec f ordered) η_ev h_fresh_some h_η_usable)
    (fun b₀ b i hu ht => ?_)
    (fun b₀ b i ht => (hc b₀ b i ht).2)
    h_machine UsE hUsE hL_off Nonterm PairEv hcovL hntL hpairL⟩⟩
  have paid := (hc b₀ b i ht).1
  unfold Reprice.price LiveFees.installedFee at paid
  rw [dif_pos hu] at paid
  exact paid

#print axioms remainingReader_of_joint_rows
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
