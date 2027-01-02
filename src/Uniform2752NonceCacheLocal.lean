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

section
variable {X C P H V : Type} (useRow : X → Prop) (base : X → C) (snap : P → X → H)
    (row : ∀ x, useRow x → V) (matchesRow : P → V → V → Prop)
    (locality : ∀ y z uy uz p, base y = base z → snap p y = snap p z →
      matchesRow p (row y uy) (row z uz)) (w : X) (uw : useRow w)
include locality uw in
theorem chooseObserved : ∃ f : C → P → H → V, ∀ y uy p,
    matchesRow p (row y uy) (f (base y) p (snap p y)) := by
  have ex (b : C) (p : P) (a : H) : ∃ v, ∀ y uy, base y = b → snap p y = a →
      matchesRow p (row y uy) v := by
    by_cases ok : ∃ z, useRow z ∧ base z = b ∧ snap p z = a
    · obtain ⟨z,uz,rfl,rfl⟩ := ok
      exact ⟨row z uz,fun y uy => locality y z uy uz p⟩
    · exact ⟨row w uw,fun y uy h e => False.elim (ok ⟨y,uy,h,e⟩)⟩
  exact ⟨fun b p a => (ex b p a).choose,fun y uy p =>
    (ex (base y) p (snap p y)).choose_spec y uy rfl rfl⟩

#print axioms chooseObserved
end

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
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
  let obs := fun (p : P) (z : carrier rows Q sites × Half × Half) => snapshot p D (tr z).h
  let val := cacheMenu rows Q sites back
  have agree : ∀ y z uy uz p, base y = base z → obs p y = obs p z →
      MenuMatch p (val y uy) (val z uz) := by
    intro y z uy uz p b e
    apply locality y z uy uz p b
    intro q mem away
    simpa only [obs,snapshot,if_pos (And.intro mem away)] using congrFun e q
  obtain ⟨f,hf⟩ := chooseObserved (fun z : carrier rows Q sites × Half × Half => (installedDraw rows Q sites back).usable z.1)
    base obs val MenuMatch agree w uw
  refine ⟨f,?_⟩
  intro y uy p
  have m := hf y uy p
  exact ⟨m.point,m.profile,m.cap,m.active,m.picked,m.upper⟩

#print axioms cacheMenu
#print axioms CacheLocal
#print axioms menuOfCache
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
