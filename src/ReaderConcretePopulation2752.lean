import Uniform2752NonceDirectCache
import ReaderMenuMaskStable2752
import Uniform2752NoncePaidBase

/-! # Concrete installed-population assembly (`RemainingReaderHypotheses` (2), K4 / Risk #6)

Wires `K0` (`Uniform2752NonceDirectCache`), `K1` (`ReaderQuarterShift2752`),
`K2` (`ReaderConcreteKernel2752`), and `K3` (`ReaderMenuMaskStable2752`) together with
`SignedRow.unusableMass`, `SignedRow.poolReadout`, `Template.realize`, and
`Draw.physical_transfer` to discharge the entire `(2)` population block
(`P`, `neSpace`, `hRows`, `Usable`, `X`, `count`, `transfer`, `tagRow`, `obsHead`,
`rowCount`, and `idle_of_unusable`) on `D := PopulationScope.domain a Q`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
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
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count unusable_of_exact_tag_counts)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (PairGrid atomLaw gameAt optionsAt tag_total)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

/-- Concrete `K0–K3` kernel and `DirectData` specification on `D := PopulationScope.domain a Q`
for a fixed signing `input`, selector `sel`, and panel map `panels`, using `C := paidBase (bank a Q) input`
and constant rows `fun _ _ => Ut₀/Us₀/Ub₀/Uo₀ (bank a Q) C`. -/
structure ConcretePopulationSpec
    (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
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
      PhysicalTag SignerLog.sub.sizes Empty) : Type 1 where
  B_ker : Type
  X_ker : Type
  [finB : Fintype B_ker]
  [finX : Fintype X_ker]
  ker : B_ker → Tables (domain a Q) → X_ker → ℚ
  dk : DecodedKernel ker
  fresh' : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T a (domain a Q) (Fin dk.N) → Bool
  same' : ∀ b l,
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let F := productFail (L2752 D) (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
    let tg := tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    Fintype.card {e : Rows tg.T a D (Fin dk.N) //
      rowBase tg.T a D (Fin dk.N) e = b ∧ oldEligible F tg.T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows tg.T a D (Fin dk.N) //
      rowBase tg.T a D (Fin dk.N) e = b ∧ fresh' e = l}
  d : DirectData (Member
    (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))))
    (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N))
  projBase : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N) → B_ker
  projBase_indep : ∀ e₁ e₂, e₁.2.1 = e₂.2.1 → e₁.2.2.2.1 = e₂.2.2.2.1 →
    projBase e₁ = projBase e₂
  live_fresh : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N) → Prop
  Q_fresh : Template Empty Supplier.Var live_fresh
  physical : Half → Half → Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N) → Tables (domain a Q)
  fixed : ∀ i j (u : {e // live_fresh e}) q, ¬ Q_fresh.mask i j (domain a Q) u q →
    physical i j u.val q = Q_fresh.fixedTable i j (domain a Q) u q
  allRows : ∀ i j c (y : Tables (domain a Q)),
    let tg := tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel
    Fintype.card {e : Rows tg.T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N) //
      (coinAt tg.T a (domain a Q) _ e, physical i j e) = (c, y)} =
    Fintype.card {e : Rows tg.T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin dk.N) //
      (coinAt tg.T a (domain a Q) _ e,
        originalAt tg.T a (domain a Q) _ installationSeed (sites a Q) e i j) = (c, y)}
  phys_on_A : ∀ i j c A y (v : {e // live_fresh e}),
    coinAt _ a (domain a Q) _ v.val = c → Q_fresh.mask i j (domain a Q) v = A →
    physical i j v.val = y → ∀ q, A q → physical i j v.val q = v.val.2.2.1 q
  ker_same : ∀ i j c A y z (v : {e // live_fresh e}),
    coinAt _ a (domain a Q) _ v.val = c → Q_fresh.mask i j (domain a Q) v = A →
    physical i j v.val = y →
    let b := projBase v.val
    let h := v.val.2.2.1
    let s := v.val.2.2.2.2.2
    ker b (overlay A h z) (dk.dec b h s) = ker b h (dk.dec b h s)
  shifted_live : ∀ i j c A y z (v : {e // live_fresh e})
    (hc : coinAt _ a (domain a Q) _ v.val = c)
    (hA : Q_fresh.mask i j (domain a Q) v = A) (hy : physical i j v.val = y),
    let b := projBase v.val
    let h := v.val.2.2.1
    let s := v.val.2.2.2.2.2
    let s' := (dk.fiberEquiv b h (overlay A h z) (dk.dec b h s)
      (ker_same i j c A y z v hc hA hy) ⟨s, rfl⟩).1
    let e' := replaceTableSlot _ a (domain a Q) Q dk v.val (overlay A h z) s'
    ∃ (hl' : live_fresh e'),
      Q_fresh.mask i j (domain a Q) ⟨e', hl'⟩ = A ∧
      physical i j e' = overlay A y z
  hlive : ∀ u,
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let F := productFail (L2752 D) (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
    let tg := tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    live_fresh (liftedMove2752 F tg.T a D Q (Fin dk.N) fresh' same' u)
  hmask : ∀ i j u,
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let F := productFail (L2752 D) (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
    let tg := tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    letI : MemberTab (Member F tg.T a D (Tp (min 4 (Q - 2)) × Fin dk.N)) D :=
      liftedMemberTab2752 F tg.T a D Q (Fin dk.N) fresh' same'
    let P := plan (compiled (directRows d hb) Q) (sites a Q)
    Q_fresh.mask i j D ⟨liftedMove2752 F tg.T a D Q (Fin dk.N) fresh' same' u, hlive u⟩ =
      P.mask i j D u
  hfix : ∀ i j u,
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let F := productFail (L2752 D) (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
    let tg := tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    letI : MemberTab (Member F tg.T a D (Tp (min 4 (Q - 2)) × Fin dk.N)) D :=
      liftedMemberTab2752 F tg.T a D Q (Fin dk.N) fresh' same'
    let P := plan (compiled (directRows d hb) Q) (sites a Q)
    Q_fresh.fixedTable i j D ⟨liftedMove2752 F tg.T a D Q (Fin dk.N) fresh' same' u, hlive u⟩ =
      P.fixedTable i j D u
  tagRow_fresh : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T a (domain a Q) (Fin dk.N) →
    Option (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B
  obsHead_fresh : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T a (domain a Q) (Fin dk.N) →
    Starts × DigTab
  hdead : ∀ e, fresh' e = false → tagRow_fresh e = none
  freshRowCount : ∀ b₀ b (r : Starts) (H : DigTab),
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let F := productFail (L2752 D) (W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
    let tg := tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel
    castQ ((((univ.filter fun e : Rows tg.T a D (Fin dk.N) =>
      tagRow_fresh e = some b ∧ obsHead_fresh e = (r, H)).card : ℚ) /
      (Fintype.card (Rows tg.T a D (Fin dk.N)) : ℚ))) =
    castQ (tg.T.w b) *
      Pr[= r | tab (fun _ : Message =>
        (config (ReaderCharge.gameAt F tg.T Q
          (slots tg.T a Q panels b₀) tg.hu b)).r0Dist)] *
      Pr[= H | tab (fun _ : Salt × Message =>
        ReaderCharge.optionsAt F tg.T Q
          (slots tg.T a Q panels b₀) b)]
  complete : SignerLog.sub.Completeness

attribute [instance] ConcretePopulationSpec.finB ConcretePopulationSpec.finX

namespace ConcretePopulationSpec
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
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
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

abbrev D (a : Adversary SignerLog.sub.sizes) (Q : ℕ) := domain a Q
abbrev hb (a : Adversary SignerLog.sub.sizes) (Q : ℕ) := bank a Q
abbrev C (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :=
  paidBase (bank a Q) input
abbrev F (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :=
  productFail (L2752 (domain a Q))
    (W2752 (fun _ _ => Ut₀ (bank a Q) (C a Q input))
      (fun _ _ => Us₀ (bank a Q) (C a Q input))
      (fun _ _ => Ub₀ (bank a Q) (C a Q input))
      (fun _ _ => Uo₀ (bank a Q) (C a Q input)))
abbrev tg (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
      (fun k => usable (F a Q input k)) → Draw) :=
  tagInputs2752 (domain a Q)
    (fun _ _ => Ut₀ (bank a Q) (C a Q input))
    (fun _ _ => Us₀ (bank a Q) (C a Q input))
    (fun _ _ => Ub₀ (bank a Q) (C a Q input))
    (fun _ _ => Uo₀ (bank a Q) (C a Q input))
    (bank a Q) (C a Q input) sel

/-- `Nonempty (Fin S.dk.N)` from `decode_kernel`'s `0 < N`. -/
def neFin : Nonempty (Fin S.dk.N) := ⟨⟨0, S.dk.hN⟩⟩

/-- Transported `MemberTab` instance (`K2` `liftedMemberTab2752`). -/
def memberTab :
    MemberTab (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)) (domain a Q) :=
  liftedMemberTab2752 (F a Q input) (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N) S.fresh' S.same'

/-- Concrete `directRows` (`K0`) under `liftedMemberTab2752`. -/
def rows :
    Member (F a Q input) (tg a Q input sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) →
      SignedRow Supplier.Var :=
  letI := S.memberTab
  directRows S.d (bank a Q)

/-- Compiled sampling template `P := plan (compiled S.rows Q) (sites a Q)`. -/
def P : Template Empty Supplier.Var
    (eligible (F a Q input) (tg a Q input sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N)) :=
  letI := S.memberTab
  plan (compiled S.rows Q) (sites a Q)

/-- `ColumnLaw` on `Q_fresh` from `K3` `columnLaw_of_fiber_shift`. -/
theorem colLaw :
    Nonempty (ColumnLaw S.Q_fresh (coinAt (tg a Q input sel).T a (domain a Q) _)
      (originalAt (tg a Q input sel).T a (domain a Q) _ installationSeed (sites a Q))) :=
  columnLaw_of_fiber_shift (tg a Q input sel).T a (domain a Q) Q S.dk S.projBase S.live_fresh
    S.Q_fresh S.physical (originalAt (tg a Q input sel).T a (domain a Q) _ installationSeed (sites a Q))
    S.projBase_indep S.fixed S.allRows S.phys_on_A S.ker_same S.shifted_live

/-- `SignedRow.Room` on `S.rows` from `K3` `liftedRoom_of_columnLaw`. -/
theorem room :
    letI := S.memberTab
    SignedRow.Room S.rows Q (sites a Q) :=
  liftedRoom_of_columnLaw (F a Q input) (tg a Q input sel).T a (domain a Q) Q S.dk S.live_fresh S.Q_fresh
    (originalAt (tg a Q input sel).T a (domain a Q) _ installationSeed (sites a Q))
    S.fresh' S.same' (Classical.choice S.colLaw) S.P S.hlive S.hmask S.hfix

/-- Unified fallback construction giving BOTH `Physical` (`Draw.physical_transfer`) AND
`PoolReadout` (`poolPopulation` / `PoolBounds`) on the SAME `b` (`opus-b1` D5). -/
theorem back_phys_and_readout :
    letI := S.memberTab
    ∃ b : LocalPool (Rows (tg a Q input sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N))
        (domain a Q) (Q - 6) → Half → Half → Tables (domain a Q),
      Nonempty (∀ i j, Physical (S.P.expanded (Q - 6) b) a installationSeed (sites a Q) i j) ∧
      Nonempty (PoolReadout (installedDraw S.rows Q (sites a Q) b)
        a (sites a Q) (Replicas S.rows Q (sites a Q))) := by
  letI := S.memberTab
  letI : Nonempty (Fin S.dk.N) := S.neFin
  let G := plan (compiled S.rows Q) (sites a Q)
  let n := Q - 6
  let orig := originalAt (tg a Q input sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N)
    installationSeed (sites a Q)
  have matchAt (i j : Half) := fillFallback
    (active (D := domain a Q) (N := n) (eligible (F a Q input) (tg a Q input sel).T a (domain a Q) _))
    (fun w => coinAt (tg a Q input sel).T a (domain a Q) _ w.1) (G.placed i j)
    (fun w => orig w.1 i j) (S.room i j)
  choose π hπ using matchAt
  let b := fun w i j => orig (π i j w).1 i j
  let B := G.expanded n b
  have hphys : ∀ i j, Physical B a installationSeed (sites a Q) i j := fun i j =>
    physicalOfPool B a installationSeed (sites a Q) i j (G.poolIndex n (π i j))
      (fun w => by
        rw [G.before_eq]
        unfold Draw.before
        split
        · rename_i h
          exact ((hπ i j).2 ⟨(G.flatten n w).1, h⟩).symm
        · rfl)
      (fun w => ((hπ i j).1 (G.flatten n w).1).symm)
  have exchanged (i j : Half) := B.free i j (G.fibres n b i j)
  choose ρ hρ using exchanged
  refine ⟨b, ⟨hphys⟩, ⟨⟨fun i j => (ρ i j).trans (G.poolIndex n (π i j)), ?_, ?_⟩⟩⟩
  · intro w i j
    change B.lastTable w i j = orig (π i j (G.flatten n (ρ i j w)).1).1 i j
    rw [← (hρ i j w).1]
    change (G.expanded n b).before _ _ _ = _
    rw [G.before_eq]
    unfold Draw.before
    split
    · rename_i h
      exact ((hπ i j).2 ⟨(G.flatten n (ρ i j w)).1, h⟩).symm
    · rfl
  · intro w i j
    exact (hρ i j w).2.symm.trans ((hπ i j).1 (G.flatten n (ρ i j w)).1).symm

/-- Chosen fallback `back` realizing BOTH `Physical` and `PoolReadout` on `S.B` (`D5`). -/
def back :
    LocalPool (Rows (tg a Q input sel).T a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N))
      (domain a Q) (Q - 6) → Half → Half → Tables (domain a Q) :=
  Classical.choose S.back_phys_and_readout

/-- Expanded physical draw `B := S.P.expanded (Q - 6) S.back` (`= installedDraw S.rows Q (sites a Q) S.back`). -/
def B := S.P.expanded (Q - 6) S.back

/-- `PoolReadout` on the exact same `S.back` and `S.B` (`D5`). -/
def readout :
    letI := S.memberTab
    PoolReadout (installedDraw S.rows Q (sites a Q) S.back)
      a (sites a Q) (Replicas S.rows Q (sites a Q)) :=
  Classical.choice (Classical.choose_spec S.back_phys_and_readout).2

/-- `Nonempty (S.P.space (Q - 6))` (`carrier_nonempty`). -/
theorem neSpace : Nonempty (S.P.space (Q - 6)) := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  letI : Nonempty S.P.spare := S.P.hasSpare
  exact carrier_nonempty (tg a Q input sel).T a (domain a Q) S.P.aux (Q - 6) (tg a Q input sel).rep_tags

/-- Positive row count `0 < Fintype.card (Rows tg.T a D (Fin dk.N))`. -/
theorem hRows : 0 < Fintype.card (Rows (tg a Q input sel).T a (domain a Q) (Fin S.dk.N)) := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  haveI := tickets_pos (tg a Q input sel).T.p (tg a Q input sel).T.p_nn
    (leaves_one (tg a Q input sel).T (tg a Q input sel).rep_tags)
  haveI := pool_nonempty a (domain a Q) (Fin S.dk.N)
  exact Fintype.card_pos

/-- Discharged `count` (`1.1.1.13.1`, via `SignedRow.unusableMass`). -/
theorem count :
    (Fintype.card {ω : S.P.space (Q - 6) // ¬ S.B.usable ω} : ℚ) =
      lostMass (F a Q input) (tg a Q input sel).T * Fintype.card (S.P.space (Q - 6)) := by
  letI := S.memberTab
  letI : Nonempty (Fin S.dk.N) := S.neFin
  exact SignedRow.unusableMass S.rows Q (sites a Q) S.back (tg a Q input sel).rep_tags

/-- Discharged `transfer` (`1.1.1.14`, via `Draw.physical_transfer` on the shared `S.back`). -/
theorem transfer :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (S.B.score a Q)) := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  have hphys : ∀ i j, Physical S.B a installationSeed (sites a Q) i j :=
    Classical.choice (Classical.choose_spec S.back_phys_and_readout).1
  exact S.B.physical_transfer a installationSeed (sites a Q) Q hphys
    (S.P.fibres (Q - 6) S.back) (scope_log a (extra a Q)) S.complete (scope_honest a (extra a Q))

/-- Transported row-level tag (`K2` `tagRow_of_perm`). -/
def tagRow : Rows (tg a Q input sel).T a (domain a Q) (Fin S.dk.N) → Option (tg a Q input sel).T.B :=
  tagRow_of_perm (F a Q input) (tg a Q input sel).T a (domain a Q) (Fin S.dk.N) S.fresh' S.same' S.tagRow_fresh

/-- Transported row-level observation head (`K2` `obsHead_of_perm`). -/
def obsHead : Rows (tg a Q input sel).T a (domain a Q) (Fin S.dk.N) → Starts × DigTab :=
  obsHead_of_perm (F a Q input) (tg a Q input sel).T a (domain a Q) (Fin S.dk.N) S.fresh' S.same' S.obsHead_fresh

/-- Discharged `idle_of_unusable` (`K2` `idle_of_perm`). -/
theorem idle_of_unusable (i : PairGrid (S.P.space (Q - 6))) (hnu : ¬ S.B.usable i.1) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  exact idle_of_perm (F a Q input) (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N)
    S.fresh' S.same' S.P S.back S.tagRow_fresh S.hdead i hnu

/-- Discharged `rowCount` (`1.1.1.13.2`, via `K2` `rowCount_card_of_perm`). -/
theorem rowCount (b₀ b : (tg a Q input sel).T.B) (r : Starts) (H : DigTab) :
    castQ ((((univ.filter fun e : Rows (tg a Q input sel).T a (domain a Q) (Fin S.dk.N) =>
      S.tagRow e = some b ∧ S.obsHead e = (r, H)).card : ℚ) /
      (Fintype.card (Rows (tg a Q input sel).T a (domain a Q) (Fin S.dk.N)) : ℚ))) =
    castQ ((tg a Q input sel).T.w b) *
      Pr[= r | tab (fun _ : Message =>
        (config (ReaderCharge.gameAt (F a Q input) (tg a Q input sel).T Q
          (slots (tg a Q input sel).T a Q panels b₀) (tg a Q input sel).hu b)).r0Dist)] *
      Pr[= H | tab (fun _ : Salt × Message =>
        ReaderCharge.optionsAt (F a Q input) (tg a Q input sel).T Q
          (slots (tg a Q input sel).T a Q panels b₀) b)] := by
  rw [tagRow, obsHead,
    rowCount_card_of_perm (F a Q input) (tg a Q input sel).T a (domain a Q) (Fin S.dk.N)
      S.fresh' S.same' S.tagRow_fresh S.obsHead_fresh b r H]
  exact S.freshRowCount b₀ b r H

/-- The exact atom and lost counts force the existing grid tag to cover every usable copy. -/
theorem unusable_of_idle (i : PairGrid (S.P.space (Q - 6))) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none →
      ¬ S.B.usable i.1 := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  let Ω := S.P.space (Q - 6)
  letI : Nonempty Ω := S.neSpace
  let H := Fin (2 ^ 128)
  let T := tg a Q input sel
  let loss := lostMass (F a Q input) T.T
  let tag := gridTag T.T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow
  let obs := gridObs T.T a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead
  let z := fun b : T.T.B => slots T.T a Q panels b
  let law := fun b : T.T.B => atomLaw (Q - 2)
    (gameAt (F a Q input) T.T Q (z b) T.hu b) (optionsAt (F a Q input) T.T Q (z b) b)
  have den : (Fintype.card (PairGrid Ω) : ℚ) = (Fintype.card Ω : ℚ) * (2 ^ 128 * 2 ^ 128) := by
    simp only [PairGrid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc]
  refine unusable_of_exact_tag_counts tag obs (fun x => S.B.usable x.1) loss T.T.w law
    T.T.w_nn (tag_total _ _ T.rep_tags T.hu T.full) S.idle_of_unusable ?_ ?_ i
  · let e : {x : PairGrid Ω // ¬ S.B.usable x.1} ≃ ({ω : Ω // ¬ S.B.usable ω} × H × H) :=
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
        invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, den]
    simp only [H, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [S.count]
  · intro b y
    rw [den]
    exact observation_count (F a Q input) T.T a (domain a Q) Q (Fin S.dk.N) S.P
      (z b) T.hu S.tagRow S.obsHead (S.rowCount b) S.hRows b y

theorem gridTag_eq_none_iff_unusable (i : PairGrid (S.P.space (Q - 6))) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none ↔
      ¬ S.B.usable i.1 :=
  ⟨S.unusable_of_idle i, S.idle_of_unusable i⟩

#print axioms gridTag_eq_none_iff_unusable
end ConcretePopulationSpec

#print axioms ConcretePopulationSpec.colLaw
#print axioms ConcretePopulationSpec.room
#print axioms ConcretePopulationSpec.back_phys_and_readout
#print axioms ConcretePopulationSpec.neSpace
#print axioms ConcretePopulationSpec.hRows
#print axioms ConcretePopulationSpec.count
#print axioms ConcretePopulationSpec.transfer
#print axioms ConcretePopulationSpec.idle_of_unusable
#print axioms ConcretePopulationSpec.rowCount
#print axioms ConcretePopulationSpec.unusable_of_idle

end
end Uniform2752.Reader.ConcretePopulation
