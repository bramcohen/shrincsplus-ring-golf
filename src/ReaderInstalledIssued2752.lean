import ReaderInstalledEvidence2752
import ReaderInstalledRunGrid2752

/-! Reached-output `Signing.IssuedAt` and `Match.issue_advance` on `selector = none`
(`1.1.1.13.4.8.2,6`, `5.6.4.1`). Replaces `PriorNode` / `selector = some` with direct
agreement on the priced `Signing.issue` service.
See ReturnAgreement2752.md §3.1 and §4.1. -/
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
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins msg opening)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (Bank request)
open _root_.Alias29.U2752.LogCap (saltWire)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace Signing
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash}

/-- Single reached-output premise at sign step `u` on the priced `selector = none` service:
the first accepted salt opening matches `issuedKey w m z` and the routed catalog packs `z`. -/
def IssuedAt (r : Signing) (d : Menu V) (h : Hash) (w : Trial Empty) (u : ℕ) : Prop :=
  ∀ m k es rel, Run w.p w.tree w.x u = ((Raw.sign m k, es), rel) →
    ∀ z, evalWithAnswerFn w.h (CappedWriter.programs .sign (w.sk, m)) = some z →
      w.kept (w.place m z) →
      opening (config r.game) (starts r.salt) (r.digest d h) m = some (issuedKey w m z) ∧
        (r.rows (issuedKey w m z)).bind (fun row => row.pack (issuedKey w m z)) = some z

theorem Match.issue_advance (x : r.Match d h w B ω i j S) {u : ℕ}
    (off : r.selector = none) (data : r.IssuedAt d h w u)
    (ag : w.Agree u) (active : w.Active u) (sign : IsSign w.p w.tree w.x u) :
    w.Agree (u + 1) := by
  obtain ⟨m, k, es, rel, node⟩ := sign
  obtain ⟨z, out, kept⟩ := active m k es rel node
  obtain ⟨op, packed⟩ := data m k es rel node z out kept
  apply trialNext w ag
  rw [node]
  apply (LogStep.sign_step CappedWriter.programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  refine Eq.trans ?_ out.symm
  rw [x.grid.service, gridServiceP, ← B.hd ω i j, x.row.layer]
  change r.reply d h m = some z
  rw [reply, off]
  unfold issue
  rw [op]
  exact packed

#print axioms Match.issue_advance
end Signing

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

/-- Member-level `IssuedAt` evidence on `selector = none` across all usable grid triples. -/
def IssuedEvidence : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1),
    let ω : {o // (installedDraw rows Q sites back).usable o} := ⟨z.1, u⟩
    let mem := indexAt rows Q sites back ω
    let r := (rows mem).signing
    let d := (compiled rows Q mem).menu
    let h := extend D ∅ (MemberTab.tab mem)
    let w := runTrial rows Q sites back inside z
    r.selector = none ∧
    ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t → r.IssuedAt d h w t

/-- Direct one-step walk agreement on `selector = none` without `PriorNode` or `selector = some`. -/
theorem advance_of_issued
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (data : IssuedEvidence rows Q sites back inside)
    (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1) :
    let w := runTrial rows Q sites back inside z
    ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t → w.Agree (t + 1) := by
  intro w t lt ag act sign
  let ω : {o // (installedDraw rows Q sites back).usable o} := ⟨z.1, u⟩
  have scan := top ω z.2.1 z.2.2
  have x := runMatch rows Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  obtain ⟨off, hissued⟩ := data z u
  exact x.issue_advance off (hissued t lt ag act sign) ag act sign

#print axioms advance_of_issued
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
