import Uniform2752NonceReturnRelation

/-! Install presecret salt and row choices for all physical outputs. See NonceCount2752.md. -/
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
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


def returnSource (t : Member F T a D R) : ReturnChoice.Source Supplier.Var :=
  let r := scanRows rows rules hb t
  ⟨(compiled (scanRows rows rules hb) Q t).menu,r.seed,ordinaryHash t,
    t.val.2.1.1,r.signing.salt,r.signing.pair⟩

def returnInput (t : Member F T a D R) : SignedRow Supplier.Var :=
  let r := rows t
  {r with signing := (returnSource rows rules hb Q t).install D r.signing}

abbrev returnRows := scanRows (returnInput rows rules hb Q) rules hb

def ReturnAgreement : Prop :=
  ∀ t, let L := (returnSource rows rules hb Q t).returns D
       ReturnChoice.Salts L ∧ ReturnChoice.BytesAgree L

theorem returnPrior (inside : trialSites a Q ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (ok : ReturnAgreement rows rules hb Q) :
    PriorEvidence (returnRows rows rules hb Q) Q sites back inside := by
  intro z u w r n _ _ act sign
  let rs := returnRows rows rules hb Q
  let ω : {o // (installedDraw rs Q sites back).usable o} := ⟨z.1,u⟩
  let t := indexAt rs Q sites back ω
  let s := returnSource rows rules hb Q t
  have scan := scanOfMembers (returnInput rows rules hb Q) rules hb Q sites back ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have fit : s.Fits D w :=
    s.fitted (r := r) (w := w) (B := installedDraw rs Q sites back)
      (ω := ω) (i := z.2.1) (j := z.2.2) x rfl rfl
      (installedCoeff rs Q sites back ω z.2.1 z.2.2) (activeTop act sign scan)
  exact s.prior fit (ok t).1 (ok t).2 (scanRows rows rules hb t).signing n

#print axioms returnPrior
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
