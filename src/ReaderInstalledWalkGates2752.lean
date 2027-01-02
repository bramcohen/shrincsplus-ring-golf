import ReaderInstalledRunGrid2752
import Uniform2752NonceDrawCharge
import Uniform2752ReaderAgreeStep2752
import ReaderVerifierRelease2752
import ReaderPopSuppliers2752

/-! # Concrete `GridData`, walk/launch gates, `release_pair`, `drawCharge_at`, and `hL_pop`
(`R.13.5.1`, `R.13.7`)

Checklist leaves:
* **`R.13.5.1`** (`ReaderInstalledWalkGates2752.concrete_gd_walk_and_gates`, census `4.5.6` /
  `1.1.1.13.4`):
  - `installedGridData`, `installedTf`, `installedGridData_Δ` (`hΔ`), `installedGridData_gate`
    (`hgate`) — unconditional (0 open premises).
  - `installedScore_le_one` (`x1`), `installedScore_le_keep` (`hX`), `installedFits` (`fits`),
    `installedHIL` (`hIL`) — unconditional given `scanAt` (discharged by `directScan`).
  - `release_of_pair` (`so`, `signal` via `VerifierRelease.release_pair`, fixing audit D2;
    `supply` is the `5.8.1–4` `Machine` + `Installed` witness).
* **`R.13.7`** (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`, census
  `1.1.1.13.5` / `5.1`):
  - `drawCharge_at` (per-`ω` `hKb` from `CopyData` + `paidBound`/`offBound`, unconditional).
  - `hL_pop_of_localPool` (`hL_pop` via `ReaderPopSuppliers2752.hL_pop_of_preExchange` on the
    `LocalPool E D (Q - 6) ≃ (E × Tables D) × Tp (Q - 6)` factorization, fixing audit D7).
-/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (event)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Contest (extend machinePrograms)
open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2754.Images (Bank request installationSeed)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open Uniform2754.Compiler.Tape.ReaderService.SitePlan (outputLabel)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
  (Machine Installed release_pair)
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace WalkGates

/-- `placeT` is idempotent on any table already satisfying `Place`. Unconditional. -/
theorem placeT_of_place {sz : Sizes} {K : Type} {m : ℕ}
    {fams : Fin m → Family sz K} {Δ : Deep sz K} {bg : Query → BitVec 256}
    {sk : SecretKey} {T : Query → BitVec 256}
    (pl : Place fams Δ bg sk T) : placeT fams Δ bg sk T = T := by
  funext q
  unfold placeT
  cases hd : deepAt Δ q with
  | some c =>
    dsimp only
    split_ifs with h
    · exact (pl.1 q c hd h.1 h.2).symm
    · rfl
  | none =>
    dsimp only
    cases hg : gateAt fams q with
    | some s =>
      dsimp only
      split_ifs with h
      · exact (pl.2.1 q s hg h).symm
      · rfl
    | none =>
      dsimp only
      split_ifs with h
      · rfl
      · exact (pl.2.2 q hd hg h).symm

/-- Rebuilding a `ReaderGateP` via `ReaderGateP.ofPlaced` from its own fields recovers it. -/
theorem readerGateP_ofPlaced_self {sz : Sizes} {K V : Type} (g : ReaderGateP sz K V) :
    ReaderGateP.ofPlaced g.Δ g.allSites g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un
      g.R g.U g.pl g.bg g.sk g.T g.ho g.hb g.rs g.us = g := by
  have hT : placeT g.fams g.Δ g.bg g.sk g.T = g.T := placeT_of_place g.place
  cases g with
  | mk Δ allSites Q zavail M hid vs fi vo un R U pl bg T sk ho hb rs us place =>
    unfold ReaderGateP.ofPlaced
    dsimp only at hT ⊢
    congr 1

/-- Deep and quarter request decoding and first-missing selection depend only on the common release. -/
theorem requests_eq_of_release {V V' : Type} (d : Menu V) (d' : Menu V')
    (S S' : Loc → BitVec 256) (h h' : Hash) (es : History size)
    (release : d.release h es = d'.release h' es) :
    deepAt (d.layer S h) = deepAt (d'.layer S' h') ∧
      miss (d.layer S h) es = miss (d'.layer S' h') es ∧
      (d.Q S h).decode = (d'.Q S' h').decode ∧
      (d.Q S h).request (d.release h) es = (d'.Q S' h').request (d'.release h') es := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · funext c
    unfold miss
    have sameKind : kind (d.layer S h) c.1 = kind (d'.layer S' h') c.1 := rfl
    have sameAvail : (d.layer S h).avail es = (d'.layer S' h').avail es := release
    rw [sameKind, sameAvail]
  · funext r
    unfold QData.request
    change (if d.release h es (locator r.p r.site).1 = true then
        if d.release h es (locator r.p r.site).2 = true then none else some ((locator r.p r.site).2, r.y)
      else some ((locator r.p r.site).1, r.x)) = _
    rw [release] <;> rfl

/-- A relocated deep family gives the same replies while the changed label is still hidden. -/
theorem deep_rule_eq_of_label_change {V V' : Type} (d : Menu V) (d' : Menu V')
    {S S' : Loc → BitVec 256} {h moved : Hash} {l : Loc} {value : Lab}
    (out : form l ≠ .out) (es : History size)
    (labels : U S' moved = Function.update (U S h) l value)
    (replies : ∀ r, r ≠ l → reply S' moved (U S' moved) r = reply S h (U S h) r)
    (cap : ∀ j : Bottom.Row, d.cap j.val = (Bottom.cap j).val)
    (cap' : ∀ j : Bottom.Row, d'.cap j.val = (Bottom.cap j).val)
    (release : d.release h es = d'.release moved es)
    (hidden : d.release h es l = false) (c : DCell) :
    deepRule (d.layer S h) es c = deepRule (d'.layer S' moved) es c := by
  let Δ := d.layer S h
  let Δ' := d'.layer S' moved
  change deepRule Δ es c = deepRule Δ' es c
  have otherHidden : d'.release moved es l = false := (congrFun release l).symm.trans hidden
  by_cases same : c.1 = l
  · have valid : form c.1 ≠ .out := same.symm ▸ out
    have noWord : deepRule Δ es c = none :=
      deepRule_none_of_hidden_output Δ d.point h d.profile d.cap rfl cap es c valid (same.symm ▸ hidden)
    have noWord' : deepRule Δ' es c = none :=
      deepRule_none_of_hidden_output Δ' d'.point moved d'.profile d'.cap rfl cap' es c valid
        (same.symm ▸ otherHidden)
    exact noWord.trans noWord'.symm
  by_cases input : l ∈ deepInputs c.1
  · have first := miss_ne_none_of_hidden_input Δ es c l rfl input hidden
    have second := miss_ne_none_of_hidden_input Δ' es c l rfl input otherHidden
    unfold deepRule
    rw [if_pos (.inr (.inl first)), if_pos (.inr (.inl second))]
  have sameKind : kind Δ c.1 = kind Δ' c.1 := rfl
  have sameAvail : Δ.avail es = Δ'.avail es := release
  have sameMiss : miss Δ es c = miss Δ' es c := by
    unfold miss
    rw [sameKind, sameAvail]
  have sameOperands : gen Δ c.1 = gen Δ' c.1 := by
    change operands (U S h) c.1 = operands (U S' moved) c.1
    rw [labels]
    exact (operands_update_of_not_input (U S h) l value c.1 input).symm
  have sameWord : Δ.D c.1 (Δ.U c.1) = Δ'.D c.1 (Δ'.U c.1) := (replies c.1 same).symm
  unfold deepRule
  rw [sameKind, sameMiss, sameOperands, sameWord]

theorem deep_rule_eq_of_refill {V V' : Type} (d : Menu V) (d' : Menu V')
    (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) (es : History size)
    (cap : ∀ j : Bottom.Row, d.cap j.val = (Bottom.cap j).val)
    (cap' : ∀ j : Bottom.Row, d'.cap j.val = (Bottom.cap j).val)
    (release : d.release h es = d'.release (refillDeep S h l word) es)
    (hidden : d.release h es l = false) (c : DCell) :
    deepRule (d.layer S h) es c = deepRule (d'.layer S (refillDeep S h l word)) es c :=
  deep_rule_eq_of_label_change d d' out es (labels_refillDeep S h l word seed out)
    (reply_refillDeep_of_other S h l word seed out) cap cap' release hidden c

theorem deep_rule_eq_of_seed_refill {V V' : Type} (d : Menu V) (d' : Menu V')
    (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256) (seed : form l = .seed)
    (es : History size) (cap : ∀ j : Bottom.Row, d.cap j.val = (Bottom.cap j).val)
    (cap' : ∀ j : Bottom.Row, d'.cap j.val = (Bottom.cap j).val)
    (release : d.release h es = d'.release (refillDeepSeed S h l word) es)
    (hidden : d.release h es l = false) (c : DCell) :
    deepRule (d.layer S h) es c =
      deepRule (d'.layer (Function.update S l word) (refillDeepSeed S h l word)) es c :=
  deep_rule_eq_of_label_change d d' (by simp [seed]) es (labels_refillDeepSeed S h l word seed)
    (reply_refillDeepSeed_of_other S h l word seed) cap cap' release hidden c

/-- The relocated deep word can affect a quarter operand only on an unavailable side. -/
theorem quarter_answer_eq_of_label_change {V V' : Type} (d : Menu V) (d' : Menu V')
    {S S' : Loc → BitVec 256} {h moved : Hash} {l : Loc} {value : Lab}
    (labels : U S' moved = Function.update (U S h) l value) (es : History size)
    (release : d.release h es = d'.release moved es)
    (hidden : d.release h es l = false) (r : Uniform2754.Calls.Wire.Ring)
    (accepted : (d.Q S h).pnonce r ↔ (d'.Q S' moved).pnonce r)
    (unchanged : (d.Q S h).Presc r → moved (ringQuery r) = h (ringQuery r)) :
    (d.Q S h).ans (d.release h) es r =
      (d'.Q S' moved).ans (d'.release moved) es r := by
  let left := (locator r.p r.site).1
  let right := (locator r.p r.site).2
  change (if d.release h es left = true ∧ d.release h es right = true then
      if (d.Q S h).Presc r then some (h (ringQuery r)) else none else none) =
    (if d'.release moved es left = true ∧ d'.release moved es right = true then
      if (d'.Q S' moved).Presc r then some (moved (ringQuery r)) else none else none)
  have sameRelease : d'.release moved es = d.release h es := release.symm
  rw [sameRelease]
  by_cases both : d.release h es left = true ∧ d.release h es right = true
  · have leftNe : left ≠ l := by
      intro same
      have visible := both.1
      rw [same, hidden] at visible
      cases visible
    have rightNe : right ≠ l := by
      intro same
      have visible := both.2
      rw [same, hidden] at visible
      cases visible
    have presc : (d.Q S h).Presc r ↔ (d'.Q S' moved).Presc r := by
      change (r.x = U S h left ∧ r.y = U S h right ∧ (d.Q S h).pnonce r) ↔
        (r.x = U S' moved left ∧ r.y = U S' moved right ∧ (d'.Q S' moved).pnonce r)
      rw [labels, Function.update_of_ne leftNe, Function.update_of_ne rightNe, accepted]
    by_cases placed : (d.Q S h).Presc r
    · simp only [if_pos both, if_pos placed, if_pos (presc.mp placed), unchanged placed]
    · simp only [if_pos both, if_neg placed, if_neg (fun seen => placed (presc.mpr seen))]
  · simp only [if_neg both]

theorem quarter_answer_eq_of_refill {V V' : Type} (d : Menu V) (d' : Menu V')
    (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256)
    (seed : form l ≠ .seed) (out : form l ≠ .out) (es : History size)
    (release : d.release h es = d'.release (refillDeep S h l word) es)
    (hidden : d.release h es l = false) (r : Uniform2754.Calls.Wire.Ring)
    (accepted : (d.Q S h).pnonce r ↔ (d'.Q S (refillDeep S h l word)).pnonce r) :
    (d.Q S h).ans (d.release h) es r =
      (d'.Q S (refillDeep S h l word)).ans (d'.release (refillDeep S h l word)) es r :=
  quarter_answer_eq_of_label_change d d' (labels_refillDeep S h l word seed out) es release hidden r accepted
    (fun _ => refillDeep_off_deep S h l word out _ ((shape_disj (base S h) (ring_shape r)).1))

theorem quarter_answer_eq_of_seed_refill {V V' : Type} (d : Menu V) (d' : Menu V')
    (S : Loc → BitVec 256) (h : Hash) (l : Loc) (word : BitVec 256) (seed : form l = .seed)
    (es : History size) (release : d.release h es = d'.release (refillDeepSeed S h l word) es)
    (hidden : d.release h es l = false) (r : Uniform2754.Calls.Wire.Ring)
    (accepted : (d.Q S h).pnonce r ↔ (d'.Q (Function.update S l word) (refillDeepSeed S h l word)).pnonce r) :
    (d.Q S h).ans (d.release h) es r =
      (d'.Q (Function.update S l word) (refillDeepSeed S h l word)).ans
        (d'.release (refillDeepSeed S h l word)) es r := by
  refine quarter_answer_eq_of_label_change d d' (labels_refillDeepSeed S h l word seed)
    es release hidden r accepted ?_
  intro _
  unfold refillDeepSeed relocateDeepQuery
  rw [(shape_disj (proto (U S h)) (ring_shape r)).1]

section installed
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)

/-- Canonical `GridData` projected from `installedDraw rows Q sites back` (`R.13.5.1`). -/
def installedGridData :
    GridData images2752.sizes Empty V
      {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω} where
  Δ ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).Δ
  allSites ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).allSites
  Q ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).Q
  zavail ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).zavail
  M ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).M
  hid ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).hid
  vs ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).vs
  fi ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).fi
  vo ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).vo
  un ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).un
  R ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).R
  U ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).U
  pl ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).pl
  bg ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).bg
  ho ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).ho
  hb ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).hb
  rs ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).rs
  us ω := ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).us

/-- Canonical table family `Tf` paired with `installedGridData` (`R.13.5.1`). -/
def installedTf
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (a' s' : Half) : Query → BitVec 256 :=
  ((SignedRow.installedDraw rows Q sites back).gate ω a' s').T

/-- Replace the installed member through the actual inverse link, retaining the other draw coordinates. -/
def installedWithMember
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (v : Member F T a D R) :
    {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω} :=
  let link := (SignedRow.plan (SignedRow.compiled rows Q) sites).link (Q - 6)
  let old := link.symm ω
  link (v, old.2.1, old.2.2.1, old.2.2.2)

theorem installedWithMember_coordinates
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (v : Member F T a D R) :
    let B := SignedRow.installedDraw rows Q sites back
    let ω' := installedWithMember rows Q sites back ω v
    SignedRow.indexAt rows Q sites back ω' = v ∧ B.suffix ω' = B.suffix ω ∧
      ((SignedRow.compiled rows Q v).tree =
          (SignedRow.compiled rows Q (SignedRow.indexAt rows Q sites back ω)).tree → B.tree ω' = B.tree ω) := by
  intro B ω'
  let link := (SignedRow.plan (SignedRow.compiled rows Q) sites).link (Q - 6)
  have coords : link.symm ω' = (v, (link.symm ω).2.1, (link.symm ω).2.2.1, (link.symm ω).2.2.2) :=
    link.symm_apply_apply _
  refine ⟨congrArg Prod.fst coords, congrArg (fun t => t.2.2.2) coords, ?_⟩
  intro ready
  change (SignedRow.compiled rows Q (link.symm ω').1).tree = (SignedRow.compiled rows Q (link.symm ω).1).tree
  rw [coords]
  exact ready

/-- On the actual installed draw a common release fixes both decoded requests. -/
theorem installed_requests_eq
    (ω ω' : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (es : History size) :
    let GD := installedGridData rows Q sites back
    (GD.zavail ω) es = (GD.zavail ω') es →
    deepAt (GD.Δ ω) = deepAt (GD.Δ ω') ∧ miss (GD.Δ ω) es = miss (GD.Δ ω') es ∧
      (GD.Q ω).decode = (GD.Q ω').decode ∧
      (GD.Q ω).request (GD.zavail ω) es = (GD.Q ω').request (GD.zavail ω') es := by
  intro GD release
  let u := SignedRow.indexAt rows Q sites back ω
  let v := SignedRow.indexAt rows Q sites back ω'
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let s := SignedRow.prepare (SignedRow.compiled rows Q) v
  let H := extend D ∅ (MemberTab.tab u)
  let G := extend D ∅ (MemberTab.tab v)
  exact requests_eq_of_release r.menu s.menu r.seed s.seed H G es release

/-- The word at a deep input in the same inverse-link member that supplies the walk. -/
def installedDeepWord
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (l : Loc) : Uniform2754.Menu.Answer :=
  let u := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let h := extend D ∅ (MemberTab.tab u)
  (reply r.seed h (U r.seed h) l).toFin

theorem installedDeepWord_operand
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (l : Loc) :
    deepOperand l (installedDeepWord rows Q sites back ω l) =
      ((installedGridData rows Q sites back).Δ ω).U l := by
  let u := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let h := extend D ∅ (MemberTab.tab u)
  have atRow : Attached r.menu r.seed h (key 0 0)
      ((SignedRow.installedDraw rows Q sites back).gate ω 0 0) :=
    attachedExpanded (SignedRow.prepare (SignedRow.compiled rows Q)) sites (Q - 6) back ω 0 0
  have layer : (installedGridData rows Q sites back).Δ ω = r.menu.layer r.seed h := atRow.layer
  rw [layer]
  exact (unfoldU r.seed h l).symm

theorem installedDeepWord_quarter_operand
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    {es : History size} {ring : Uniform2754.Calls.Wire.Ring} {l : Loc} {y : Lab}
    (request : ((installedGridData rows Q sites back).Q ω).request
      ((installedGridData rows Q sites back).zavail ω) es ring = some (l, y)) :
    Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label (installedDeepWord rows Q sites back ω l)) =
      ((installedGridData rows Q sites back).Q ω).Z l := by
  let u := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let h := extend D ∅ (MemberTab.tab u)
  have atRow : Attached r.menu r.seed h (key 0 0)
      ((SignedRow.installedDraw rows Q sites back).gate ω 0 0) :=
    attachedExpanded (SignedRow.prepare (SignedRow.compiled rows Q)) sites (Q - 6) back ω 0 0
  have quarter : (installedGridData rows Q sites back).Q ω = r.menu.Q r.seed h := atRow.quarter
  have row : l.2.1.val = 2 := by
    rw [quarter, QData.request] at request
    split_ifs at request <;> first
      | contradiction
      | exact congrArg (fun x : Loc × Lab => x.1.2.1.val) (Option.some.inj request).symm
  rw [quarter]
  change Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label
    (installedDeepWord rows Q sites back ω l)) = U r.seed h l
  simpa [deepOperand, outputLabel, row] using (unfoldU r.seed h l).symm

/-- Deep and quarter requests consult the same release rule on the installed draw. -/
theorem installed_release_eq_avail
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω}) :
    ((installedGridData rows Q sites back).Δ ω).avail = (installedGridData rows Q sites back).zavail ω := by
  let u := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let h := extend D ∅ (MemberTab.tab u)
  have atRow : Attached r.menu r.seed h (key 0 0)
      ((SignedRow.installedDraw rows Q sites back).gate ω 0 0) :=
    attachedExpanded (SignedRow.prepare (SignedRow.compiled rows Q)) sites (Q - 6) back ω 0 0
  change ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).Δ.avail =
    ((SignedRow.installedDraw rows Q sites back).gate ω 0 0).zavail
  rw [atRow.layer, atRow.release] <;> rfl

/-- A location hidden at the selected installed step was hidden on its entire strict prefix. -/
theorem installed_release_hidden_on_prefix
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    {i j : ℕ} (le : i ≤ j) (l : Loc) :
    let B := SignedRow.installedDraw rows Q sites back
    let GD := installedGridData rows Q sites back
    let p := gridServiceP GD.Δ B.suffix ω
    GD.zavail ω (Run p (B.tree ω) (B.labels ω) j).1.2 l = false →
    GD.zavail ω (Run p (B.tree ω) (B.labels ω) i).1.2 l = false := by
  intro B GD p hidden
  let u := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) u
  let h := extend D ∅ (MemberTab.tab u)
  have atRow : Attached r.menu r.seed h (key 0 0) (B.gate ω 0 0) :=
    attachedExpanded (SignedRow.prepare (SignedRow.compiled rows Q)) sites (Q - 6) back ω 0 0
  have release : GD.zavail ω = r.menu.release h := atRow.release
  rw [release] at hidden ⊢
  exact hidden_on_prefix r.menu.point h r.menu.profile r.menu.cap p (B.tree ω) (B.labels ω) le l hidden

/-- Discharges `RemainingReaderHypotheses.hΔ` unconditionally (`R.13.5.1`). -/
theorem installedGridData_Δ :
    (installedGridData rows Q sites back).Δ =
      (SignedRow.installedDraw rows Q sites back).layer :=
  funext fun ω => (SignedRow.installedDraw rows Q sites back).hd ω 0 0

/-- Discharges `RemainingReaderHypotheses.hgate` unconditionally (`R.13.5.1`). -/
theorem installedGridData_gate :
    (installedGridData rows Q sites back).gate (installedTf rows Q sites back) =
      (SignedRow.installedDraw rows Q sites back).gate := by
  funext ω a' s'
  exact readerGateP_ofPlaced_self ((SignedRow.installedDraw rows Q sites back).gate ω a' s')

variable (inside : trialSites a Q ⊆ D)

/-- Discharges `RemainingReaderHypotheses.x1` unconditionally (`R.13.5.1`). -/
theorem installedScore_le_one (ω : SignedRow.carrier rows Q sites) (a' s' : Half) :
    (SignedRow.installedDraw rows Q sites back).score a Q ω a' s' ≤ 1 :=
  (SignedRow.installedDraw rows Q sites back).score_le a Q ω a' s'

/-- Discharges `RemainingReaderHypotheses.hX` unconditionally (`R.13.5.1`). -/
theorem installedScore_le_keep
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (a' s' : Half) :
    (SignedRow.installedDraw rows Q sites back).score a Q ω.1 a' s' ≤
      ind (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).Keep := by
  rw [(SignedRow.installedDraw rows Q sites back).score_eq a Q ω.1 a' s']
  apply le_of_eq
  congr 1
  apply propext
  unfold Draw.keep Trial.Keep
  have htab : (fun q : D =>
      extend D ∅ ((SignedRow.installedDraw rows Q sites back).lastTable ω.1 a' s') q.val) =
      (SignedRow.installedDraw rows Q sites back).lastTable ω.1 a' s' := by
    funext q
    simp [extend]
  rw [htab]
  rfl

/-- Discharges `RemainingReaderHypotheses.fits` from `Trial.fits` via `OnDraw` (`R.13.5.1`). -/
theorem installedFits (hb : Bank.book ⊆ D)
    (top : ∀ ω i j, SignedRow.scanAt rows Q sites back ω i j)
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (a' s' : Half)
    (keep : (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).Keep)
    (gen : ¬ IGen (key a' s')
      (gridServiceP (installedGridData rows Q sites back).Δ
        (SignedRow.installedDraw rows Q sites back).suffix ω)
      ((SignedRow.installedDraw rows Q sites back).tree ω)
      ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6))
    (off : ¬ ∃ j < Q - 6, gridIEP (installedGridData rows Q sites back).Δ
      (SignedRow.installedDraw rows Q sites back).suffix
      (SignedRow.installedDraw rows Q sites back).tree
      (SignedRow.installedDraw rows Q sites back).labels
      ((installedGridData rows Q sites back).gate (installedTf rows Q sites back))
      ω a' s' j)
    (i : ℕ) (hi : i < Q - 6)
    (sign : IsSign
      (gridServiceP (installedGridData rows Q sites back).Δ
        (SignedRow.installedDraw rows Q sites back).suffix ω)
      ((SignedRow.installedDraw rows Q sites back).tree ω)
      ((SignedRow.installedDraw rows Q sites back).labels ω) i) :
    (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).Fits i := by
  let B := SignedRow.installedDraw rows Q sites back
  let w := SignedRow.runTrial rows Q sites back inside (ω.1, a', s')
  have onGrid : OnDraw w B ω a' s' :=
    SignedRow.grid rows Q sites back ω a' s' inside hb (top ω a' s')
  rw [installedGridData_Δ, installedGridData_gate] at gen off sign
  have wgen : ¬ IGen w.sk w.p w.tree w.x w.N := by
    rw [onGrid.seed, onGrid.service, onGrid.tree, onGrid.labels, onGrid.size]
    exact gen
  have woff : ¬ ∃ j < w.N, w.E j := by
    rw [onGrid.size, onGrid.event]
    exact off
  have wi : i < w.N := by rw [onGrid.size]; exact hi
  have wsign : IsSign w.p w.tree w.x i := by
    rw [onGrid.service, onGrid.tree, onGrid.labels]
    exact sign
  exact w.fits keep wgen woff i wi wsign

/-- Discharges `RemainingReaderHypotheses.hIL` from `Trial.hIL` via `OnDraw` + `scopeWalk`
(`R.13.5.1`). -/
theorem installedHIL (hb : Bank.book ⊆ D)
    (top : ∀ ω i j, SignedRow.scanAt rows Q sites back ω i j)
    (ω : {ω : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable ω})
    (a' s' : Half)
    (launch : ILaunch (machinePrograms images2752) (key a' s')
      (gridDestP (installedGridData rows Q sites back).Δ
        (SignedRow.installedDraw rows Q sites back).suffix
        (SignedRow.installedDraw rows Q sites back).tree
        (SignedRow.installedDraw rows Q sites back).labels
        ((installedGridData rows Q sites back).gate (installedTf rows Q sites back)) ω a' s')
      (gridServiceP (installedGridData rows Q sites back).Δ
        (SignedRow.installedDraw rows Q sites back).suffix ω)
      ((SignedRow.installedDraw rows Q sites back).tree ω)
      ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6)
      (gridIEP (installedGridData rows Q sites back).Δ
        (SignedRow.installedDraw rows Q sites back).suffix
        (SignedRow.installedDraw rows Q sites back).tree
        (SignedRow.installedDraw rows Q sites back).labels
        ((installedGridData rows Q sites back).gate (installedTf rows Q sites back)) ω a' s')
      (fun i => (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).Active i)
      (fun i => (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).Fits i)) :
    (SignedRow.runTrial rows Q sites back inside (ω.1, a', s')).I := by
  let B := SignedRow.installedDraw rows Q sites back
  let w := SignedRow.runTrial rows Q sites back inside (ω.1, a', s')
  have onGrid : OnDraw w B ω a' s' :=
    SignedRow.grid rows Q sites back ω a' s' inside hb (top ω a' s')
  have hagree : ∀ q ∈ D,
      gridDestP B.layer B.suffix B.tree B.labels B.gate ω a' s' q = w.h q := by
    intro q mem
    rw [onGrid.hash, Draw.lastTable, dif_pos ω.property]
    simp only [extend, dif_pos mem]
    rfl
  rw [installedGridData_Δ, installedGridData_gate] at launch
  obtain ⟨i, hi, agree, sign, inactive, early, off, fits⟩ := launch
  apply w.hIL
  refine ⟨i, by rw [onGrid.size]; exact hi, ?_, ?_, inactive, ?_, ?_, fits⟩
  · have hwalk := (scopeWalk w hagree onGrid.domain i).1
    change real programs w.sk w.h w.p w.tree i = Run w.p w.tree w.x i
    rw [← hwalk, onGrid.seed, onGrid.service, onGrid.tree, onGrid.labels]
    exact agree
  · rw [onGrid.service, onGrid.tree, onGrid.labels]
    exact sign
  · intro j hj sj
    apply early j hj
    rw [← onGrid.service, ← onGrid.tree, ← onGrid.labels]
    exact sj
  · rw [onGrid.event]
    exact off

end installed

/-- Audit D2 (`R.13.5.1`, `5.8.7`): derives a single `(xsA, yA)` choice together with both
`StepsOff` (`so`) and `signal` directly from `VerifierRelease.release_pair`.
Premise `supply` (`Machine` + `Installed` witness on the terminal history) is owned by `5.8.1–4`. -/
theorem release_of_pair {K : Type} (pg : Programs _root_.Alias29.U2752.size) (sk : SecretKey)
    (h : Hash) (p : Service _root_.Alias29.U2752.size (K × Coord))
    (t : Raw _root_.Alias29.U2752.size Bool) (x : K × Coord → Label)
    (N : ℕ) (Kp Gen Fail E : Prop) (bad : ℕ → Prop)
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ (xs : List Answer) (y : Answer), ∃ m pk, ∃ (d : Decoded h m), ∃ need log g r T,
        Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need point2752 xs y E g r T)) :
    ∃ b : List Answer × Answer,
      StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E
        point2752 b.1 b.2 N ∧
      (Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
        event point2752 b.1 b.2 → E) := by
  by_cases hC : Kp ∧ ¬ Gen ∧ (¬ ∃ j < N, bad j) ∧
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) ∧ ¬ Fail ∧ ¬ E
  · obtain ⟨hkp, hng, hnb, hag, hnf, hne⟩ := hC
    obtain ⟨xs, y, m, pk, d, need, log, g, r, T, hm, ⟨hi⟩⟩ := supply hkp hng hnb hag hnf hne
    exact ⟨(xs, y), release_pair pg sk h p t x N Kp Gen Fail E bad point2752 xs y
      (fun hf => absurd hf hnf)
      (fun _ _ _ _ _ _ => ⟨m, pk, d, need, log, g, r, T, hm, ⟨hi⟩⟩)⟩
  · exact ⟨([], 0), release_pair pg sk h p t x N Kp Gen Fail E bad point2752 [] 0
      (fun _ => rfl)
      (fun hkp hng hnb hag hnf hne => False.elim (hC ⟨hkp, hng, hnb, hag, hnf, hne⟩))⟩

/-- Audit D7 (`R.13.7`, `5.1`): derives `hL_pop` on `LocalPool E D N` directly from
`ReaderPopSuppliers2752.hL_pop_of_preExchange` using `Equiv.prodAssoc E (Tables D) (Tp N)`. -/
theorem hL_pop_of_localPool {E : Type} [Fintype E] {D : Finset Query} {N : ℕ}
    (hN : N ≤ 2 ^ 127)
    (Us : LocalPool E D N → Prop) (UsE : E × Tables D → Prop)
    (L : LocalPool E D N → Half → Half → Prop)
    (hUs : ∀ e d, Us (e.1, e.2, d) → UsE e)
    (hL_off : ∀ ω a' s', ¬ Us ω → ¬ L ω a' s')
    (Nonterm : {e : E × Tables D // UsE e} → Half → Half → Fin N → Tp N → Prop)
    (PairEv : {e : E × Tables D // UsE e} → Half → Half → Fin N → Fin N → Tp N → Prop)
    (hcov : ∀ (e : {e : E × Tables D // UsE e}) a' s' d, L (e.1.1, e.1.2, d) a' s' →
      (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin N, v < u ∧ PairEv e a' s' v u d)
    (hnt : ∀ (e : {e : E × Tables D // UsE e}) a' s' (i : Fin N),
      (∑ d : Tp N, ind (Nonterm e a' s' i d)) ≤
        Short2755.Windows.floorQ ^ 2 * (Fintype.card (Tp N) : ℚ))
    (hpair : ∀ (e : {e : E × Tables D // UsE e}) a' s' (v u : Fin N), v < u →
      (∑ d : Tp N, ind (PairEv e a' s' v u d)) ≤
        Short2755.Windows.floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ)) :
    (∑ ω, ∑ a', ∑ s', ind (L ω a' s')) ≤
      ((Fintype.card (LocalPool E D N) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (N : ℚ) * Short2755.Windows.floorQ ^ 2) := by
  have h := hL_pop_of_preExchange (H := 2 ^ 128) (N := N) Us UsE
    (Equiv.prodAssoc E (Tables D) (Tp N)) hN L hUs hL_off Nonterm PairEv hcov hnt hpair
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Catch C3 (`R.13.7`): pointwise per-exterior `hKb` bound (`119808 * places ≤ stars + 119808 * mids`
when `B.usable ω`, and `≤ 3115008 * 2^40 * (2^128 * 2^128)` when `¬ B.usable ω`).
Unconditional given `copies : ∀ z, CopyData B π issue C z`. -/
theorem drawCharge_at {Ω K V : Type} [Fintype Ω] {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) {T : P → Type} {C : Type}
    (π : ∀ p, Ω × Half × Half → T p) (issue : P → Ω × Half × Half → Prop)
    (copies : ∀ z, CopyData B π issue C z) (ω : Ω) :
    let Kc := Population.places π (marked π issue)
    119808 * (∑ a' : Half, ∑ s' : Half, Kc ω a' s') ≤
      (∑ a' : Half, ∑ s' : Half, drawStars B ω a' s') +
      119808 * (∑ a' : Half, ∑ s' : Half, drawMids B ω a' s') +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128 : ℕ) : ℚ) * ind (¬ B.usable ω) := by
  intro Kc
  by_cases hu : B.usable ω
  · have hind : ind (¬ B.usable ω) = 0 := by
      unfold ind
      rw [if_neg (not_not.mpr hu)]
    rw [hind, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a' _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s' _
    let a := copies (ω, a', s')
    have grid := a.grid hu
    have bound := paidBound a.trial Subtype.val a.visits a.gates Subtype.val_injective
      (a.prior hu) (drawCoupled a.trial B ⟨ω, hu⟩ a' s' grid)
    rw [grid.service, grid.tree, grid.labels, grid.size] at bound
    change 119808 * Population.places π (marked π issue) ω a' s' ≤
      drawStars B ω a' s' + 119808 * drawMids B ω a' s'
    rw [places_card, drawStars, dif_pos hu, drawMids, dif_pos hu]
    exact bound
  · have hind : ind (¬ B.usable ω) = 1 := by
      unfold ind
      rw [if_pos hu]
    have hstar : (∑ a' : Half, ∑ s' : Half, drawStars B ω a' s') = 0 :=
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun s' _ => by
        rw [drawStars, dif_neg hu]
    have hmid : (∑ a' : Half, ∑ s' : Half, drawMids B ω a' s') = 0 :=
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun s' _ => by
        rw [drawMids, dif_neg hu]
    rw [hind, mul_one, hstar, hmid, mul_zero, add_zero, zero_add]
    have hpt : ∀ a' s' : Half, 119808 * Kc ω a' s' ≤ 3115008 * 2 ^ 40 := by
      intro a' s'
      let a := copies (ω, a', s')
      have hoff := offBound (publicLaunch Subtype.val a.visits a.gates Subtype.val_injective).real
      change 119808 * Population.places π (marked π issue) ω a' s' ≤ 3115008 * 2 ^ 40
      rw [places_card]
      have hmul : 119808 * (Fintype.card (Marks π issue (ω, a', s')) : ℚ) ≤
          119808 * (26 * 2 ^ 40 : ℚ) :=
        mul_le_mul_of_nonneg_left hoff (by norm_num)
      linarith
    have hsum : 119808 * (∑ a' : Half, ∑ s' : Half, Kc ω a' s') ≤
        ∑ _a' : Half, ∑ _s' : Half, (3115008 * 2 ^ 40 : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a' _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s' _
      exact hpt a' s'
    refine hsum.trans (le_of_eq ?_)
    have hcard : (Fintype.card Half : ℚ) = (2 ^ 128 : ℕ) := by
      rw [Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring

#print axioms placeT_of_place
#print axioms requests_eq_of_release
#print axioms installedWithMember_coordinates
#print axioms installed_requests_eq
#print axioms readerGateP_ofPlaced_self
#print axioms deep_rule_eq_of_label_change
#print axioms deep_rule_eq_of_refill
#print axioms deep_rule_eq_of_seed_refill
#print axioms quarter_answer_eq_of_label_change
#print axioms quarter_answer_eq_of_refill
#print axioms quarter_answer_eq_of_seed_refill
#print axioms installedGridData_Δ
#print axioms installedGridData_gate
#print axioms installedDeepWord_operand
#print axioms installedDeepWord_quarter_operand
#print axioms installed_release_eq_avail
#print axioms installed_release_hidden_on_prefix
#print axioms installedScore_le_one
#print axioms installedScore_le_keep
#print axioms installedFits
#print axioms installedHIL
#print axioms release_of_pair
#print axioms hL_pop_of_localPool
#print axioms drawCharge_at
end WalkGates
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
