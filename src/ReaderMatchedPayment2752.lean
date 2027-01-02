import ReaderOpportunityPayment2752
import ReaderWalkFee2752

/-! R.13.3, fixed projection variant. The price and mark refer to the
same walk at a present point. The desk is never replaced. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open _root_.Alias29.TableRun (erun)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count_le suffix_bill)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Channel (states)
open Uniform2754.Compiler (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign
   IGen ILaunch StepsOff HitDQ HitMid HitUp J readerGamma readerGamma')
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Supplier)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (runTrial IssuedEvidence directScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra sites trials messages)
open scoped ENNReal Classical BigOperators
noncomputable section

namespace Reprice

variable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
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
open Uniform2754.Compiler.Tape.ReaderService

def offer (x : Present S) (i : Fin (Q - 2 - 4)) :=
  let b := x.val.1
  let tg := ConcretePopulationSpec.tg a Q input sel
  let p := proj.panels (domain a Q) tg.T b
  let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
  p.offerAt (machinePrograms images2752) a g (obs S x.val.2) (seedBid (proj.desk b).quote) i

/-- u1. Replay includes the padding and cached branches before any desk lookup. -/
theorem payable_suffix_on_replay (x : Present S) :
    let b := x.val.1
    let tg := ConcretePopulationSpec.tg a Q input sel
    let s := (proj.panels (domain a Q) tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
    let u := obs S x.val.2
    s.suffixFee u.2.2 (s.cleanCore g u) = ∑ i, castQ (offer S x i).rate.fee := by
  let tg := ConcretePopulationSpec.tg a Q input sel
  let b := x.val.1
  let p := proj.panels (domain a Q) tg.T b
  let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
  exact p.walk_suffixFee (machinePrograms images2752) a g (obs S x.val.2)
    (seedBid (proj.desk b).quote) (panels_cls (domain a Q) tg.T proj.leaf b)

variable (L : BeforeBids a Q input sel proj S)

def PriceMatch (x : Present S) : Prop :=
  L.fee x.val.2.1 x.val.2.2.1 x.val.2.2.2 ≤ ∑ i, (offer S x i).rate.fee

/-- u2. The selected tag pays the matched price in the outer currency. -/
theorem matched_price_to_hfee (x : Present S) (h : PriceMatch S L x) :
    let b := x.val.1
    let tg := ConcretePopulationSpec.tg a Q input sel
    let s := (proj.panels (domain a Q) tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
    let u := obs S x.val.2
    castQ (L.fee x.val.2.1 x.val.2.2.1 x.val.2.2.2) ≤ s.suffixFee u.2.2 (s.cleanCore g u) := by
  unfold PriceMatch at h
  exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr h)).trans
    ((ReaderCharge.cast_sum_le (fun i => (offer S x i).rate.fee) univ).trans
      (payable_suffix_on_replay S x).symm.le)

/-- A terminal signal or one affordable target on this very replay suffices. -/
def HitMatch (x : Present S) : Prop :=
  let b := x.val.1
  let tg := ConcretePopulationSpec.tg a Q input sel
  let p := proj.panels (domain a Q) tg.T b
  let pg := machinePrograms images2752
  let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
  let u := obs S x.val.2
  L.η x.val.2.1 x.val.2.2.1 x.val.2.2.2 →
    signal g ((p.tag pg a (Q - 2)).terminalCore g u) ∨
      ∃ i : Fin (Q - 2 - 4), let d := offer S x i
        d.rate.k ≤ p.walkBalance pg a g u (seedBid (proj.desk b).quote) i + 1 ∧
        ((univ.filter d.target).card : ℚ) ≤ 2^256 * physicalCap d.row ∧
        d.target (u.2.2 (Suffix.idx i))

/-- u3. Keep the original projection, fee, event and all nonsuffix evidence. -/
def remainingReaderHypotheses_of_spec
    (pays : ∀ x, PriceMatch S L x) (hits : ∀ x, HitMatch S L x) :
    RemainingReaderHypotheses a Q input sel proj S := by
  refine {
    fee := L.fee
    η := L.η
    idle := L.idle
    hfee := fun b₀ b i ht => ?_
    hη := fun b₀ b i ht => ?_
    GD := L.GD
    Tf := L.Tf
    hΔ := L.hΔ
    hgate := L.hgate
    Keep := L.Keep
    I := L.I
    L := L.L
    y := L.y
    Active := L.Active
    hAct := L.hAct
    issued := L.issued
    Fits := L.Fits
    xsA := L.xsA
    yA := L.yA
    D0 := L.D0
    M := L.M
    A := L.A
    H0 := L.H0
    Z := L.Z
    Hu := L.Hu
    Kc := L.Kc
    star := L.star
    Jx := L.Jx
    x1 := L.x1
    hX := L.hX
    fits := L.fits
    hIL := L.hIL
    so := L.so
    signal := L.signal
    hD0 := L.hD0
    hM := L.hM
    hA := L.hA
    hJ := L.hJ
    d0 := L.d0
    m0 := L.m0
    a0 := L.a0
    z0 := L.z0
    j0 := L.j0
    eD := L.eD
    eM := L.eM
    eA := L.eA
    budget := L.budget
    hI_pop := L.hI_pop
    hKb := L.hKb
    hL_pop := L.hL_pop }
  · exact matched_price_to_hfee S L ⟨(b, i), ht⟩ (pays _)
  · let x : Present S := ⟨(b, i), ht⟩
    let tg := ConcretePopulationSpec.tg a Q input sel
    let p := proj.panels (domain a Q) tg.T b
    let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
    exact (p.walk_covers (machinePrograms images2752) a g (obs S i)
      (seedBid (proj.desk b).quote) (panels_cls (domain a Q) tg.T proj.leaf b)
      (L.η i.1 i.2.1 i.2.2) (L.fee i.1 i.2.1 i.2.2) (pays x) (hits x)).1

#print axioms payable_suffix_on_replay
#print axioms matched_price_to_hfee
#print axioms remainingReaderHypotheses_of_spec
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
