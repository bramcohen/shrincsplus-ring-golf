import ReaderInstalledSuffixBill2752

/-! InstalledWinnerLog2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config erun signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind liveJ liveH0 liveZ liveHu liveStar rowFee ind readerGamma readerGamma' Mid
    h2_2752 h3_2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Machine Installed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

theorem installed_reader_zero_totals
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    {S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)}
    (spec : ConcreteDirectSpec a Q low hi input sel proj S) :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    let B := S.B
    (∑ ω, ∑ r, ∑ s, LiveFees.installedD0 B GD ω r s) = 0 ∧
    (∑ ω, ∑ r, ∑ s, LiveFees.installedM B ω r s) = 0 ∧
    (∑ ω, ∑ r, ∑ s, LiveFees.installedA B GD ω r s) = 0 :=
  (mass_transfer_and_pointwise_budget spec).2.2.2.2

#print axioms installed_reader_zero_totals

section WinnerInputs
variable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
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

variable
    (upper_basis :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      Physical.UpperBasis (PoolReadout.Basis a (Replicas V.rows Q (sites a Q))))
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
    (h_usable_tag : ∀ i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6)),
      let V := S.winnerSpec f ordered
      letI : Nonempty (Fin V.dk.N) := V.neFin
      gridTag _ _ a (domain a Q) Q (Fin V.dk.N) V.P V.tagRow i = none → ¬ V.B.usable i.1)
    (h_η_off : ∀ i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6)),
      let V := S.winnerSpec f ordered
      letI : Nonempty (Fin V.dk.N) := V.neFin
      gridTag _ _ a (domain a Q) Q (Fin V.dk.N) V.P V.tagRow i = none → ¬ η_ev i.1 i.2.1 i.2.2)
    (h_suffix_fee : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6)))
        (hu : (S.winnerSpec f ordered).B.usable i.1),
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      let D := domain a Q
      let hb := bank a Q
      let C := paidBase hb input
      let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
      let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
      let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
      let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
      let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
      let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
      let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        rowFee (LiveFees.r6Row V.B GD ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u)
    (h_suffix_hit : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6))),
      let V := S.winnerSpec f ordered
      let D := domain a Q
      let hb := bank a Q
      let C := paidBase hb input
      let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
      let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
      let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
      let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
      let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
      let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
      let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        η_ev i.1 i.2.1 i.2.2 → s.marked g u)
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
      a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) × Tables (domain a Q) → Prop)
    (hUsE : ∀ e d, (S.winnerSpec f ordered).B.usable (e.1, e.2, d) → UsE e)
    (hL_off : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ L_ev ω a' s')
    (Nonterm : {e // UsE e} → Half → Half → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (PairEv : {e // UsE e} → Half → Half → Fin (Q - 6) → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (hcovL : ∀ (e : {e // UsE e}) a' s' d, L_ev (e.1.1, e.1.2, d) a' s' →
      (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin (Q - 6), v < u ∧ PairEv e a' s' v u d)
    (hntL : ∀ (e : {e // UsE e}) a' s' (i : Fin (Q - 6)),
      (∑ d : Tp (Q - 6), ind (Nonterm e a' s' i d)) ≤ floorQ ^ 2 * (Fintype.card (Tp (Q - 6)) : ℚ))
    (hpairL : ∀ (e : {e // UsE e}) a' s' (v u : Fin (Q - 6)), v < u →
      (∑ d : Tp (Q - 6), ind (PairEv e a' s' v u d)) ≤
        floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp (Q - 6)) : ℚ))

def installed_reader : LogReader a Q :=
  logReaderOfInputs a Q low hi input sel proj (S.winnerSpec f ordered)
    (remainingReaderHypotheses_of_winner (low := low) (hi := hi) (proj := proj)
      S f ordered upper_basis h_upper_rows famD famM famA η_ev L_ev
      h_usable_tag h_η_off h_suffix_fee h_suffix_hit h_machine UsE hUsE hL_off
      Nonterm PairEv hcovL hntL hpairL)

def installed_reader_of_release
    (rel : let V := S.winnerSpec f ordered
           letI := V.memberTab
           ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout) :
    LogReader a Q :=
  logReaderOfInputs a Q low hi input sel proj (S.winnerSpec f ordered)
    (remainingReaderHypotheses_of_spec
      (winnerDirectSpecOfRelease (low := low) (hi := hi) (proj := proj)
        S f ordered famD famM famA η_ev L_ev h_usable_tag h_η_off
        h_suffix_fee h_suffix_hit h_machine UsE hUsE hL_off Nonterm PairEv
        hcovL hntL hpairL rel))

#print axioms installed_reader
#print axioms installed_reader_of_release
end WinnerInputs
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
