import ReaderInstalledRunGrid2752

/-! Comparisons at a single ordinary member and a single catalog ticket.
See ReaderSameLayer2752 and ShellInterfaces2752 section 9. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

theorem sameLayer {V : Type} {d : Menu V} {S : Loc → BitVec 256}
    {h : Hash} {k k' : SecretKey}
    {g g' : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h k g) (b : Attached d S h k' g') :
    g.Δ = g'.Δ ∧ g.fams = g'.fams :=
  ⟨a.layer.trans b.layer.symm, a.families.trans b.families.symm⟩

theorem sameTicket {rows : TicketRow.Table} {q : TicketRow.Key}
    {z z' : Signature CappedWriter.size}
    (hp : (rows q).bind (fun row => row.pack q) = some z)
    (hp' : (rows q).bind (fun row => row.pack q) = some z') : z = z' :=
  Option.some.inj (hp.symm.trans hp')

#print axioms sameLayer
#print axioms sameTicket

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary CappedWriter.size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

theorem ordinaryLayer (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half) :
    let u := indexAt rows Q sites back ω
    ((installedDraw rows Q sites back).gate ω i j).Δ =
      (compiled rows Q u).menu.layer (rows u).seed (extend D ∅ u.val.2.2.1) :=
  (attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω i j).layer

theorem sameGateFields (ω : {o // (installedDraw rows Q sites back).usable o})
    (i j i' j' : Half) :
    let B := installedDraw rows Q sites back
    let g := B.gate ω i j
    let g' := B.gate ω i' j'
    g.Δ = g'.Δ ∧ g.fams = g'.fams ∧ g.M = g'.M ∧ g.hid = g'.hid ∧ g.U = g'.U := by
  have a := attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω i j
  have b := attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω i' j'
  obtain ⟨layer,fams⟩ := sameLayer a b
  obtain ⟨m,h,u⟩ := gateFields rows Q sites back ω i j
  obtain ⟨m',h',u'⟩ := gateFields rows Q sites back ω i' j'
  exact ⟨layer,fams,m.trans m'.symm,h.trans h'.symm,u.trans u'.symm⟩

#print axioms ordinaryLayer
#print axioms sameGateFields
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
