import Uniform2752NonceRecorded

/-! See NonceRun2752.md. -/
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

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier rows Q sites × Half × Half → C)

def cacheMenu (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1) : Menu V :=
  (rows (indexAt rows Q sites back ⟨z.1,u⟩)).menu

def CacheLocal : Prop :=
  ∀ (y z : carrier rows Q sites × Half × Half)
    (uy : (installedDraw rows Q sites back).usable y.1)
    (uz : (installedDraw rows Q sites back).usable z.1)
    (p : P), base y = base z →
    (∀ q ∈ D, Away p q → (runTrial rows Q sites back inside y).h q =
      (runTrial rows Q sites back inside z).h q) →
    MenuMatch p (cacheMenu rows Q sites back y uy) (cacheMenu rows Q sites back z uz)

theorem menuOfCache (locality : CacheLocal rows Q sites back inside base)
    (w : carrier rows Q sites × Half × Half)
    (uw : (installedDraw rows Q sites back).usable w.1) :
    ∃ rebuild, MenuRows rows Q sites back inside base rebuild := by
  let tr := runTrial rows Q sites back inside
  let U := {z : carrier rows Q sites × Half × Half //
    (installedDraw rows Q sites back).usable z.1}
  let fitsRow := fun (b : C) (p : P) (H : Hash) (z : U) =>
    base z.val = b ∧ snapshot p D (tr z.val).h = H
  let pick := fun (b : C) (p : P) (H : Hash) =>
    if h : ∃ z, fitsRow b p H z then Classical.choose h else (⟨w,uw⟩ : U)
  refine ⟨fun b p H => cacheMenu rows Q sites back (pick b p H).val (pick b p H).property, ?_⟩
  intro y uy p
  let H := snapshot p D (tr y).h
  let z := pick (base y) p H
  have ex : ∃ z, fitsRow (base y) p H z := ⟨⟨y,uy⟩,rfl,rfl⟩
  have hz : fitsRow (base y) p H z := by
    dsimp only [z,pick]
    rw [dif_pos ex]
    exact Classical.choose_spec ex
  have eq : ∀ q ∈ D, Away p q → (tr y).h q = (tr z.val).h q := by
    intro q mem away
    have e := congrFun hz.2.symm q
    simpa only [H,snapshot,if_pos (And.intro mem away)] using e
  have m := locality y z.val uy z.property p hz.1.symm eq
  exact ⟨m.point,m.profile,m.cap,m.active,m.picked,m.upper⟩

#print axioms cacheMenu
#print axioms CacheLocal
#print axioms menuOfCache
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
