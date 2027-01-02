import Uniform2752CertificateReader
import Uniform2752NonceInstalledRows2752

/-! InstalledWinnerPopulation2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.Counter92 (Salt)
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
open _root_.Uniform2752.Reader.ConcreteKernel
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

structure InstalledRows
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw)
    (panels : (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel).T.B →
      PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty) : Type 1 where
  d : DirectData (Member
    (F a Q input)
    (tg a Q input sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N))
  live_fresh : Rows (tg a Q input sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N) → Prop
  Q_fresh : Template Empty Supplier.Var live_fresh
  physical : Half → Half → Rows (tg a Q input sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N) → Tables (domain a Q)
  fixed : ∀ i j (u : {e // live_fresh e}) q, ¬ Q_fresh.mask i j (domain a Q) u q →
    physical i j u.val q = Q_fresh.fixedTable i j (domain a Q) u q
  allRows : ∀ i j c (y : Tables (domain a Q)),
    let tg := tg a Q input sel
    Fintype.card {e : Rows tg.T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N) //
      (coinAt tg.T a (domain a Q) _ e, physical i j e) = (c, y)} =
    Fintype.card {e : Rows tg.T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N) //
      (coinAt tg.T a (domain a Q) _ e,
        originalAt tg.T a (domain a Q) _ installationSeed (sites a Q) e i j) = (c, y)}
  phys_on_A : ∀ i j c A y (v : {e // live_fresh e}),
    coinAt _ a (domain a Q) _ v.val = c → Q_fresh.mask i j (domain a Q) v = A →
    physical i j v.val = y → ∀ q, A q → physical i j v.val q = v.val.2.2.1 q
  preserved : ∀ i j c A y z (v : {e // live_fresh e}),
    coinAt _ a (domain a Q) _ v.val = c → Q_fresh.mask i j (domain a Q) v = A →
    physical i j v.val = y →
    let b := v.val.2.1.1
    let h := v.val.2.2.1
    let s := v.val.2.2.2.2.2
    let seed := ((InstalledPosterior.decoded a Q input).dec b h s).1
    InstalledPosterior.rowDecisions a Q input (overlay A h z) seed =
      InstalledPosterior.rowDecisions a Q input h seed ∧
    InstalledPosterior.carryOfTop b (overlay A h z) = InstalledPosterior.carryOfTop b h ∧
    InstalledPosterior.observedWords a Q (overlay A h z) = InstalledPosterior.observedWords a Q h
  shifted_live : ∀ i j c A y z (v : {e // live_fresh e})
    (hc : coinAt _ a (domain a Q) _ v.val = c)
    (hA : Q_fresh.mask i j (domain a Q) v = A) (hy : physical i j v.val = y),
    let b := v.val.2.1.1
    let h := v.val.2.2.1
    let s := v.val.2.2.2.2.2
    let ok := preserved i j c A y z v hc hA hy
    let s' := ((InstalledPosterior.decoded a Q input).fiberEquiv b h (overlay A h z) ((InstalledPosterior.decoded a Q input).dec b h s)
      (InstalledPosterior.kernel_congr a Q input b ((InstalledPosterior.decoded a Q input).dec b h s) ok.1 ok.2.1 ok.2.2) ⟨s, rfl⟩).1
    let e' := replaceTableSlot _ a (domain a Q) Q (InstalledPosterior.decoded a Q input) v.val (overlay A h z) s'
    ∃ (hl' : live_fresh e'),
      Q_fresh.mask i j (domain a Q) ⟨e', hl'⟩ = A ∧
      physical i j e' = overlay A y z
  hlive : ∀ u,
    let D := domain a Q
    let hb := bank a Q
    let F := F a Q input
    let tg := tg a Q input sel
    live_fresh (liftedMove2752 F tg.T a D Q (Fin (InstalledPosterior.decoded a Q input).N) (installedFresh (input := input) (sel := sel)) (installedFresh_same (input := input) (sel := sel)) u)
  hmask : ∀ i j u,
    let D := domain a Q
    let hb := bank a Q
    let F := F a Q input
    let tg := tg a Q input sel
    letI : MemberTab (Member F tg.T a D (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N)) D :=
      liftedMemberTab2752 F tg.T a D Q (Fin (InstalledPosterior.decoded a Q input).N) (installedFresh (input := input) (sel := sel)) (installedFresh_same (input := input) (sel := sel))
    let P := plan (compiled (directRows d hb) Q) (sites a Q)
    Q_fresh.mask i j D ⟨liftedMove2752 F tg.T a D Q (Fin (InstalledPosterior.decoded a Q input).N) (installedFresh (input := input) (sel := sel)) (installedFresh_same (input := input) (sel := sel)) u, hlive u⟩ =
      P.mask i j D u
  hfix : ∀ i j u,
    let D := domain a Q
    let hb := bank a Q
    let F := F a Q input
    let tg := tg a Q input sel
    letI : MemberTab (Member F tg.T a D (Tp (min 4 (Q - 2)) × Fin (InstalledPosterior.decoded a Q input).N)) D :=
      liftedMemberTab2752 F tg.T a D Q (Fin (InstalledPosterior.decoded a Q input).N) (installedFresh (input := input) (sel := sel)) (installedFresh_same (input := input) (sel := sel))
    let P := plan (compiled (directRows d hb) Q) (sites a Q)
    Q_fresh.fixedTable i j D ⟨liftedMove2752 F tg.T a D Q (Fin (InstalledPosterior.decoded a Q input).N) (installedFresh (input := input) (sel := sel)) (installedFresh_same (input := input) (sel := sel)) u, hlive u⟩ =
      P.fixedTable i j D u
  proposal : Rows (tg a Q input sel).T a (domain a Q) (Fin (InstalledPosterior.decoded a Q input).N) →
    Option (tg a Q input sel).T.B
  obsHead_fresh : Rows (tg a Q input sel).T a (domain a Q) (Fin (InstalledPosterior.decoded a Q input).N) →
    Starts × DigTab
  activeCount : ∀ b (r : Starts) (H : DigTab),
    let D := domain a Q
    let hb := bank a Q
    let F := F a Q input
    let tg := tg a Q input sel
    castQ ((((univ.filter fun e : Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N) =>
      (installedFresh (input := input) (sel := sel)) e = true ∧ proposal e = some b ∧ obsHead_fresh e = (r, H)).card : ℚ) /
      (Fintype.card (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) : ℚ))) =
    castQ (tg.T.w b) *
      Pr[= r | tab (fun _ : Message =>
        (config (Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.gameAt F tg.T Q
          (slots tg.T a Q panels b) tg.hu b)).r0Dist)] *
      Pr[= H | tab (fun _ : Salt × Message =>
        Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.optionsAt F tg.T Q
          (slots tg.T a Q panels b) b)]
  complete : _root_.Alias29.U2752.SignerLog.sub.Completeness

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

def installedPopulation (R : InstalledRows a Q input sel panels) :
    ConcretePopulationSpec a Q input sel panels where
  B_ker := RawTable
  X_ker := InstalledPosterior.Payload
  finB := inferInstance
  finX := inferInstance
  ker := InstalledPosterior.kernel a Q input
  dk := InstalledPosterior.decoded a Q input
  fresh' := installedFresh (input := input) (sel := sel)
  same' := installedFresh_same (input := input) (sel := sel)
  d := R.d
  projBase := fun e => e.2.1.1
  projBase_indep := fun _ _ h _ => congrArg Prod.fst h
  live_fresh := R.live_fresh
  Q_fresh := R.Q_fresh
  physical := R.physical
  fixed := R.fixed
  allRows := R.allRows
  phys_on_A := R.phys_on_A
  ker_same := by
    intro i j c A y z v hc hA hy b h t
    have ok := R.preserved i j c A y z v hc hA hy
    exact InstalledPosterior.kernel_congr a Q input b
      ((InstalledPosterior.decoded a Q input).dec b h t) ok.1 ok.2.1 ok.2.2
  shifted_live := R.shifted_live
  hlive := R.hlive
  hmask := R.hmask
  hfix := R.hfix
  tagRow_fresh := fun e =>
    if installedFresh (input := input) (sel := sel) e then R.proposal e else none
  obsHead_fresh := R.obsHead_fresh
  hdead := by
    intro e he
    simp [he]
  freshRowCount := by
    intro b₀ b r H D hb C F tg
    refine Eq.trans ?_ (R.activeCount b r H)
    refine congrArg (fun X : Finset (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) =>
      castQ ((X.card : ℚ) / (Fintype.card (Rows tg.T a D (Fin (InstalledPosterior.decoded a Q input).N)) : ℚ))) ?_
    ext e
    cases h : installedFresh (input := input) (sel := sel) e <;> simp [h]
  complete := R.complete

#print axioms installedPopulation
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
