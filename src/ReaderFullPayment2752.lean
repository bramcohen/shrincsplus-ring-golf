import ReaderOpportunityPayment2752

/-! R.13.3. The full fee and marked event at the selected desk give a
canonical suffix choice. See ReaderReprice2752.md. -/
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB (traceChoices)
open _root_.Alias29.U2754.Digest (Answer)

private theorem fee_iff {q : ℕ} (s : ServiceTag q)
    (g : Game Answer) (u : ReaderAtom q) (x : ℚ) :
    castQ x ≤ s.suffixFee u.2.2 (s.cleanCore g u) ↔ x ≤ s.rateSum g u := by
  have nn (i : Fin (q-4)) :
      0 ≤ (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx i)).rate.fee := by
    unfold ServiceTag.tick traceChoices
    exact (s.policy.valid _ _ _).1
  have nonneg : 0 ≤ s.rateSum g u := sum_nonneg fun i _ => nn i
  have eq : castQ (s.rateSum g u) = s.suffixFee u.2.2 (s.cleanCore g u) := by
    unfold ServiceTag.rateSum ServiceTag.suffixFee castQ
    rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (nn i))]
  rw [← eq]
  exact (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr nonneg)).trans
    (Rat.cast_le (K := ℝ))

def tagAt (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :=
  letI : Nonempty (Fin S.dk.N) := S.neFin
  gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i

def fullPayment : PairValues (S.P.space (Q - 6)) := fun ω j k =>
  match tagAt S (ω, j, k) with
  | none => 0
  | some b =>
    let tg := ConcretePopulationSpec.tg a Q input sel
    let s := (proj.panels (domain a Q) tg.T b).tag (machinePrograms images2752) a (Q - 2)
    s.rateSum (selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b)
      (obs S (ω, j, k))

def fullEvent : S.P.space (Q - 6) → Fin (2^128) → Fin (2^128) → Prop := fun ω j k =>
  match tagAt S (ω, j, k) with
  | none => False
  | some b =>
    let tg := ConcretePopulationSpec.tg a Q input sel
    let s := (proj.panels (domain a Q) tg.T b).tag (machinePrograms images2752) a (Q - 2)
    s.marked (selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b)
      (obs S (ω, j, k))

def completeAtFull (L : BeforeBids a Q input sel proj S)
    (cost : L.fee = fullPayment S) (event : L.η = fullEvent S) :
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
  · have h : tagAt S (i.1, i.2.1, i.2.2) = some b := ht
    rw [cost, fullPayment, h]
    exact ReaderCharge.cast_sum_le _ univ
  · have h : tagAt S (i.1, i.2.1, i.2.2) = some b := ht
    rw [event, fullEvent, h]
    exact fun hit => hit

variable (H : RemainingReaderHypotheses a Q input sel proj S)

theorem fee_bound (ω : S.P.space (Q - 6)) (j k : Fin (2^128)) :
    H.fee ω j k ≤ fullPayment S ω j k := by
  unfold fullPayment
  cases ht : tagAt S (ω, j, k) with
  | none =>
    have e := H.idle (ω, j, k) ht
    have n : 0 ≤ ind (H.η ω j k) := by unfold ind; split <;> norm_num
    exact (le_add_of_nonneg_right n).trans (le_of_eq e)
  | some b =>
    let tg := ConcretePopulationSpec.tg a Q input sel
    let s := (proj.panels (domain a Q) tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := selectedGame (a := a) (Q := Q) (input := input) (sel := sel) (proj := proj) b
    exact (fee_iff s g (obs S (ω, j, k)) _).mp (H.hfee b b (ω, j, k) ht)

variable (present : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    tagAt S i = none → ¬ S.B.usable i.1)

include present in
theorem event_bound (ω : {ω // S.B.usable ω}) (j k : Fin (2^128)) :
    H.η ω.val j k → fullEvent S ω.val j k := by
  unfold fullEvent
  cases ht : tagAt S (ω.val, j, k) with
  | none => exact (present _ ht ω.property).elim
  | some b => exact H.hη b b (ω.val, j, k) ht

include present in
theorem fixed_iff :
    Nonempty (RemainingReaderHypotheses a Q input sel proj S) ↔
    ∃ L : BeforeBids a Q input sel proj S,
      L.fee = fullPayment S ∧ L.η = fullEvent S := by
  constructor
  · rintro ⟨R⟩
    refine ⟨{
      fee := fullPayment S
      η := fullEvent S
      idle := fun i ht => ?_
      GD := R.GD
      Tf := R.Tf
      hΔ := R.hΔ
      hgate := R.hgate
      Keep := R.Keep
      I := R.I
      L := R.L
      y := R.y
      Active := R.Active
      hAct := R.hAct
      issued := R.issued
      Fits := R.Fits
      xsA := R.xsA
      yA := R.yA
      D0 := R.D0
      M := R.M
      A := R.A
      H0 := R.H0
      Z := R.Z
      Hu := R.Hu
      Kc := R.Kc
      star := R.star
      Jx := R.Jx
      x1 := R.x1
      hX := R.hX
      fits := R.fits
      hIL := R.hIL
      so := ?_
      signal := ?_
      hD0 := R.hD0
      hM := R.hM
      hA := R.hA
      hJ := R.hJ
      d0 := R.d0
      m0 := R.m0
      a0 := R.a0
      z0 := R.z0
      j0 := R.j0
      eD := R.eD
      eM := R.eM
      eA := R.eA
      budget := fun ω j k => (R.budget ω j k).trans (fee_bound S R ω j k)
      hI_pop := R.hI_pop
      hKb := R.hKb
      hL_pop := R.hL_pop }, rfl, rfl⟩
    · have h : tagAt S (i.1, i.2.1, i.2.2) = none := ht
      simp [fullPayment, fullEvent, h, ind]
    · intro ω j k keep positive gen inputs agree inactive upper inp miss
      exact R.so ω j k keep positive gen inputs agree inactive upper inp
        (fun h => miss (event_bound S R present ω j k h))
    · intro ω j k keep gen inputs agree hit
      exact event_bound S R present ω j k (R.signal ω j k keep gen inputs agree hit)
  · rintro ⟨L, cost, event⟩
    exact ⟨completeAtFull S L cost event⟩

#print axioms completeAtFull
#print axioms fee_bound
#print axioms event_bound
#print axioms fixed_iff
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
