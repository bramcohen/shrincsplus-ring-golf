import Uniform2752NonceMenuView
import ReaderInstalledRunGrid2752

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
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
    (base : carrier rows Q sites × Half × Half → C)
    (secret : C → SecretKey) (rebuild : C → P → Hash → Menu V)

def MenuRows : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1)
    (p : P), let t := indexAt rows Q sites back ⟨z.1,u⟩
    let H := (runTrial rows Q sites back inside z).h
    MenuMatch p (compiled rows Q t).menu (rebuild (base z) p (snapshot p D H))

variable (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (menus : MenuRows rows Q sites back inside base rebuild)

include keyAt hb messages menus in
theorem rowViews (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1) (p : P) :
    let G := (installedDraw rows Q sites back).gate ⟨z.1,u⟩ z.2.1 z.2.2
    let H := (runTrial rows Q sites back inside z).h
    let v := (menuRecipe secret rebuild).view (base z) p (snapshot p D H)
    SameFields packetPlace p (viewOf G) v ∧ SameFields packetPlace p v (viewOf G) := by
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let h := extend D ∅ (MemberTab.tab t)
  let d := (compiled rows Q t).menu
  have atRow : Attached d (rows t).seed h (key z.2.1 z.2.2) (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  obtain ⟨md,hid,up⟩ := gateFields rows Q sites back ω z.2.1 z.2.2
  have result := savedView atRow (lastKeeps B ω z.2.1 z.2.2)
    (fun c => hb (Bank.included (show (deepQuery c).1 = 0 from rfl)))
    messages md hid up (menus z u p)
  dsimp only [menuRecipe]
  rw [keyAt z]
  exact result

include keyAt hb messages menus in
theorem recorded :
    Recorded (installedDraw rows Q sites back) base (runTrial rows Q sites back inside)
      (menuRecipe secret rebuild) where
  active := by
    intro z u p q ne
    have keep := trialKept a Q (installedDraw rows Q sites back) inside
      (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back) z u
    change (runTrial rows Q sites back inside z).kept = _ at keep
    rw [keep]
    exact (menus z u p).active q ne
  fromRow := fun z u p =>
    (rowViews rows Q sites back inside base secret rebuild keyAt hb messages menus z u p).1
  toRow := fun z u p =>
    (rowViews rows Q sites back inside base secret rebuild keyAt hb messages menus z u p).2

#print axioms rowViews
#print axioms recorded
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
