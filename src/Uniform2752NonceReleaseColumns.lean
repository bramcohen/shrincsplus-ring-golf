import Uniform2752NonceFamilyColumns

/-! NonceReleaseColumns2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


variable (L : Member F T a D R → History size → Query → Bool)
    (i j : Half) (t : Member F T a D R)

theorem releaseProjection :
    FamilyColumns.project ((directPlan hb Q sites { d with release := L }).gate t i j).fams =
      FamilyColumns.project ((directPlan hb Q sites d).gate t i j).fams := by
  funext k
  fin_cases k <;> rfl

theorem releaseMask :
    (directPlan hb Q sites { d with release := L }).mask i j D t =
      (directPlan hb Q sites d).mask i j D t := by
  let g := (directPlan hb Q sites d).gate t i j
  have eq := FamilyColumns.N1_eq (releaseProjection d hb Q sites L i j t)
  exact congrArg (fun a => fun q : ↥D => q.val ∈ Nfree (N0 g.Δ a) g.sk) eq

theorem releaseFixedTable :
    (directPlan hb Q sites { d with release := L }).fixedTable i j D t =
      (directPlan hb Q sites d).fixedTable i j D t := by
  let src := Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.source
    (prepare (compiled (directRows d hb) Q))
  let O := src.recordAt t
  let ans := O.answers D (key i j) (sites (key i j)) t.val.2.1.1 (src.seedAt t) (src.saltAt t)
  have eq := FamilyColumns.place_eq O.Δ O.Δ.bg (key i j) ans
    (releaseProjection d hb Q sites L i j t)
  funext q
  exact congrFun eq q.val

#print axioms releaseProjection
#print axioms releaseMask
#print axioms releaseFixedTable
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
