import Uniform2752NonceTopOptional

/-! Retain the actual normalized scan and use its pair in the signing panel. See NonceCount2752.md. -/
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


theorem installedCoeff (ω : {w // (installedDraw rows Q sites back).usable w}) (i j : Half) :
    TopReplay.CoeffAt (key i j) (indexAt rows Q sites back ω).val.2.1.1
      (extend D ∅ ((installedDraw rows Q sites back).lastTable ω.val i j)) := by
  let sk := key i j
  let r := (indexAt rows Q sites back ω).val.2.1.1
  let z := (installedDraw rows Q sites back).lastTable ω.val i j
  have eq : z ∘ select (installationSeed sk) D (sites sk) = scatter r := by
    apply gather_bij.1
    exact (installedRaw rows Q sites back ω i j).trans
      ((Equiv.ofBijective gather gather_bij).apply_symm_apply r).symm
  intro b
  rw [TopReplay.seedEq]
  simp only [extend,dif_pos (sites (key i j) b)]
  exact congrFun eq b

def memberScan (t : Member F T a D R) :=
  TopReplay.normalized t.val.2.1.1 (ordinaryHash t)

def scanInput (t : Member F T a D R) : SignedRow Supplier.Var :=
  let m := rows t
  let held := TopReplay.keptScan t.val.2.1.1 (ordinaryHash t)
  {m with signing := {m.signing with pair := (memberScan t).getD m.signing.pair},
          input := {m.input with keep := fun q => m.input.keep q ∨ held q,
                                 fixed := fun q => m.input.fixed q ∨ held q}}

abbrev scanRows := poolRows (scanInput rows) rules hb

theorem scanOptional (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w})
    (i j : Half) :
    evalWithAnswerFn (extend D ∅ ((installedDraw (scanRows rows rules hb) Q sites back).lastTable
      ω.val i j)) (Top.root Top.scanFull (key i j)) =
      memberScan (indexAt (scanRows rows rules hb) Q sites back ω) := by
  let rs := scanRows rows rules hb
  let t := indexAt rs Q sites back ω
  let B := installedDraw rs Q sites back
  have a : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω i j
  exact TopReplay.optional a (lastKeeps B ω i j) hb
    (installedCoeff rs Q sites back ω i j) rfl
    (fun _ mem => ⟨.inl (.inr mem),.inl (.inr mem)⟩)

def ScanSuccess (F : J → Failures) (T : Tags J Z) (a : Adversary size)
    (D : Finset Query) (R : Type) :=
  ∀ t : Member F T a D R, (memberScan t).isSome = true

theorem scanOfMembers (ok : ScanSuccess F T a D R)
    (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w}) (i j : Half) :
    scanAt (scanRows rows rules hb) Q sites back ω i j := by
  let t := indexAt (scanRows rows rules hb) Q sites back ω
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp (ok t)
  unfold scanAt
  rw [scanOptional rows rules hb Q sites back ω i j]
  change memberScan t = some ((memberScan t).getD (rows t).signing.pair)
  rw [eq]
  rfl

#print axioms installedCoeff
#print axioms scanOptional
#print axioms scanOfMembers
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
