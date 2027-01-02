import ReaderMaskAccepted2752
import Uniform2752NonceCatalogMatch
import Uniform2752NonceDirectCache

/-! # `IssuedEvidence` assembly on `directRows` (`R.13.4.3`, census `4.5.4`, `5.7.2–4`)

Checklist leaf: **`R.13.4.3`** (`Uniform2752NonceProducedAgreement2752.produced_agreement_and_issued_evidence`).
Constructs the canonical `ReturnChoice.Source` per installed member (`sourceOfDirect`), proves
`fitted_of_direct` unconditionally on any active signing step, and reduces
`SignedRow.IssuedEvidence (directRows d hb) Q sites back inside` on the shared `back` (Catch C3)
to the four premises below. Note (audit D3/D4): `h_prod` (`ProducedAgreement`) and `h_excl`
(`paidSplit` → `MaskExcludes`) wait on `carbon-2` §4 and are not claimed discharged here.

Premises of `issuedEvidence_of_direct` and their owning checklist leaves / Census rows:
* `h_catalog`: `d.catalog mem = CatalogMatch.routedRows (sourceOfDirect d hb Q mem) D` (definitional
  instantiation of `DirectData.catalog`, `R.13.4.3` / `4.5.4`).
* `h_act_sub`: `(compiled (directRows d hb) Q mem).menu.active p → d.accepted mem p` (Catch C1,
  `R.13.4.2` / `4.5.7`).
* `h_excl`: `OpeningWinner.MaskExcludes` (`R.13.4.2`, audit D4 waiting on `carbon-2` §4).
* `h_prod`: `ReturnChoice.Source.ProducedAgreement` (`R.13.4.3`, audit D3 waiting on `carbon-2` §4).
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
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins msg)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2754.Images (request installationSeed)
open Uniform2752.Digest (Place pick)
open Uniform2752.Digest.Payment (held)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}

/-- Canonical `ReturnChoice.Source` attached to an installed member of `directRows d hb`. -/
def sourceOfDirect (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    [MemberTab (Member F T a D R) D] (Q : ℕ) (mem : Member F T a D R) :
    ReturnChoice.Source Supplier.Var where
  menu := (compiled (directRows d hb) Q mem).menu
  seed := (directRows d hb mem).seed
  hash := extend D ∅ (MemberTab.tab mem)
  raw := mem.val.2.1.1
  salt := (directRows d hb mem).signing.salt
  pair := (directRows d hb mem).signing.pair

/-- Every usable triple on `directRows d hb` with an active signing step satisfies
`(sourceOfDirect d hb Q mem).Fits D w`. Unconditional (zero open census premises). -/
theorem fitted_of_direct (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    [MemberTab (Member F T a D R) D] (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (z : carrier (directRows d hb) Q sites × Half × Half)
    (u : (installedDraw (directRows d hb) Q sites back).usable z.1)
    {t : ℕ}
    (act : (runTrial (directRows d hb) Q sites back inside z).Active t)
    (sign : IsSign (runTrial (directRows d hb) Q sites back inside z).p
      (runTrial (directRows d hb) Q sites back inside z).tree
      (runTrial (directRows d hb) Q sites back inside z).x t) :
    let ω : {o // (installedDraw (directRows d hb) Q sites back).usable o} := ⟨z.1, u⟩
    let mem := indexAt (directRows d hb) Q sites back ω
    (sourceOfDirect d hb Q mem).Fits D
      (runTrial (directRows d hb) Q sites back inside z) := by
  let ω : {o // (installedDraw (directRows d hb) Q sites back).usable o} := ⟨z.1, u⟩
  let mem := indexAt (directRows d hb) Q sites back ω
  let w := runTrial (directRows d hb) Q sites back inside z
  have scan := directScan d hb Q sites back ω z.2.1 z.2.2
  have x := runMatch (directRows d hb) Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (_root_.Alias29.U2754.Images.Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have top : evalWithAnswerFn w.h (root scanFull w.sk) = some (sourceOfDirect d hb Q mem).pair :=
    activeTop act sign scan
  exact ReturnChoice.Source.fitted x rfl rfl
    (installedCoeff (directRows d hb) Q sites back ω z.2.1 z.2.2) top

/-- Discharges `IssuedEvidence (directRows d hb) Q sites back inside` on the shared `back`
by composing `directFixed`, `fitted_of_direct`, `TracedReceipt.tracedOf` (`place_eq_picked`),
`hlive_of_kept`, and `CatalogMatch.issuedAt_of_routed`.
Premises: `h_catalog` (`4.5.4`), `h_act_sub` (`4.5.7` / Catch C1), `h_excl` (`4.5.7` /
`8.2.7.5.2.5`), `h_prod` (`4.5.4` / `5.7.2–4`). -/
theorem issuedEvidence_of_direct (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    [MemberTab (Member F T a D R) D] (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (h_catalog : ∀ mem, d.catalog mem =
      CatalogMatch.routedRows (sourceOfDirect d hb Q mem) D)
    (h_act_sub : ∀ mem p,
      (compiled (directRows d hb) Q mem).menu.active p → d.accepted mem p)
    (h_excl : ∀ (z : carrier (directRows d hb) Q sites × Half × Half)
      (u : (installedDraw (directRows d hb) Q sites back).usable z.1) (m : Message),
      let mem := indexAt (directRows d hb) Q sites back ⟨z.1, u⟩
      OpeningWinner.MaskExcludes (runTrial (directRows d hb) Q sites back inside z)
        (d.accepted mem) (directRows d hb mem).signing.pair m)
    (h_prod : ∀ mem, ReturnChoice.Source.ProducedAgreement (sourceOfDirect d hb Q mem) D) :
    IssuedEvidence (directRows d hb) Q sites back inside := by
  intro z u
  let ω : {o // (installedDraw (directRows d hb) Q sites back).usable o} := ⟨z.1, u⟩
  let mem := indexAt (directRows d hb) Q sites back ω
  let w := runTrial (directRows d hb) Q sites back inside z
  let s := sourceOfDirect d hb Q mem
  refine ⟨rfl, ?_⟩
  intro t _ _ act sign
  have scan := directScan d hb Q sites back ω z.2.1 z.2.2
  have x := runMatch (directRows d hb) Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (_root_.Alias29.U2754.Images.Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have fit : s.Fits D w := fitted_of_direct d hb Q sites back inside messages z u act sign
  have hsub : ∀ q, w.kept q → (directRows d hb mem).signing.accepted q :=
    fun q hq => h_act_sub mem q (x.active ▸ hq)
  have hexcl : ∀ m, OpeningWinner.MaskExcludes w (directRows d hb mem).signing.accepted
      (directRows d hb mem).signing.pair m :=
    fun m => h_excl z u m
  have htraced : ∀ m z0, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z0 →
      w.kept (w.place m z0) →
      ∃ l : ReturnChoice.Source.Receipt,
        l.At s w m (issuedKey w m z0) z0 ∧ l.Traced :=
    fun m z0 out _ =>
      ReturnChoice.Source.tracedOf (accepted := (directRows d hb mem).signing.accepted)
        fit out (hexcl m) (MaskAccepted.place_eq_picked w rfl s.pair m z0)
  have hlive : ∀ m z0, evalWithAnswerFn w.h (programs .sign (w.sk, m)) = some z0 →
      w.kept (w.place m z0) →
      ∀ (p : Place), pick (mark (directRows d hb mem).signing.pair)
        (answer (tailEntry w.sk m) w.h
          (Classical.choose (show ∃ u0 : ℕ, u0 < 2 ^ 25 ∧
            Signer.IssueWire.wire.salt z0 = saltAt (tailEntry w.sk m) w.h u0 by
            have top : evalWithAnswerFn w.h (root scanFull w.sk) =
                some (directRows d hb mem).signing.pair := fit.2.2.2.1
            obtain ⟨T0, _, _, _, run, halt, buf, arr, ready⟩ :=
              _root_.Alias29.U2752.SignerLog.CapIssue.Writer.from_result
                _root_.Alias29.U2752.LogCap.BootProof.physicalBootGoal out
            obtain ⟨_, boot⟩ :=
              (_root_.Alias29.U2752.LogCap.BootProof.topAgreement w.sk m w.h
                (directRows d hb mem).signing.pair top).returned
            obtain ⟨u0, _, _, _, hu0, _, _, _, _, _, _, _, hs, _, _⟩ :=
              OpeningWinner.scanWinner w (directRows d hb mem).signing.accepted
                (directRows d hb mem).signing.pair m (hexcl m) top boot run halt buf
                (2 ^ 25) rfl arr (_root_.Alias29.U2752.LogCap.BootProof.scanOfReady ready)
                _root_.Alias29.U2752.SignerLog.Reader.Plan.start
            exact ⟨u0, hu0, hs⟩))) = some p → held w.kept p := by
    intro m z0 out kept
    have hex : ∃ u0 : ℕ, u0 < 2 ^ 25 ∧
        Signer.IssueWire.wire.salt z0 = saltAt (tailEntry w.sk m) w.h u0 := by
      have top : evalWithAnswerFn w.h (root scanFull w.sk) =
          some (directRows d hb mem).signing.pair := fit.2.2.2.1
      obtain ⟨T0, _, _, _, run, halt, buf, arr, ready⟩ :=
        _root_.Alias29.U2752.SignerLog.CapIssue.Writer.from_result
          _root_.Alias29.U2752.LogCap.BootProof.physicalBootGoal out
      obtain ⟨_, boot⟩ :=
        (_root_.Alias29.U2752.LogCap.BootProof.topAgreement w.sk m w.h
          (directRows d hb mem).signing.pair top).returned
      obtain ⟨u0, _, _, _, hu0, _, _, _, _, _, _, _, hs, _, _⟩ :=
        OpeningWinner.scanWinner w (directRows d hb mem).signing.accepted
          (directRows d hb mem).signing.pair m (hexcl m) top boot run halt buf
          (2 ^ 25) rfl arr (_root_.Alias29.U2752.LogCap.BootProof.scanOfReady ready)
          _root_.Alias29.U2752.SignerLog.Reader.Plan.start
      exact ⟨u0, hu0, hs⟩
    have hspec := Classical.choose_spec hex
    exact MaskAccepted.hlive_of_kept w rfl (directRows d hb mem).signing.pair m z0
      (Classical.choose hex) hspec.1 hspec.2 kept
  exact CatalogMatch.issuedAt_of_routed x rfl hsub (h_catalog mem) (directFixed d hb Q mem)
    (h_prod mem) fit rfl hexcl htraced hlive t

#print axioms sourceOfDirect
#print axioms fitted_of_direct
#print axioms issuedEvidence_of_direct
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
