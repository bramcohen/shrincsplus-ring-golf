import Uniform2752NonceReaderInputs
import Uniform2752NonceInactiveCount

/-! Direct population at the chosen pool readout. See ShellNonce2752 and NonceSplice2752. -/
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
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]

def AtDraw (inside : trialSites a Q ⊆ D) : Prop :=
  let B := installedDraw rows Q sites back
  let tr := runTrial rows Q sites back inside
  ReaderAllowance.Inputs B.usable (drawStars B) (drawMids B)
    (fun o i j => (tr (o,i,j)).I)

section
variable {C : Type} (inside : trialSites a Q ⊆ D)
open Physical
variable {L W : Type} [Fintype C] [Fintype L] [Fintype W]
    {A : C → Type} [∀ b, Fintype (A b)] [∀ b, Nonempty (A b)]
    {Aux : C → L → Type} [∀ b k, Fintype (Aux b k)]
    (splitAt : ∀ b k, W ≃ A b × Aux b k) (perm : ∀ b, L → Equiv.Perm (A b))
    (ψ : ∀ b, Tab D ≃ L × A b)
    (sd : C → BitVec 128) (cover : ∀ b l, request (sd b) l ∈ D) (r : C → RawTable)
    (idx : ((carrier rows Q sites) × Half × Half) ≃ C × L × W) (hb : Bank.book ⊆ D)


theorem atDrawOfGrid [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (secret : C → SecretKey)
    (ev : CacheEvidence rows Q sites back inside (fun z => (idx z).1))
    (links : InactiveRanks rows Q sites back inside splitAt perm ψ sd cover r idx hb secret ev)
    (grid : RunGrid (installedDraw rows Q sites back) (fun z => (idx z).1)
      (destination splitAt perm ψ sd cover r idx) hb (compute secret)
      (runTrial rows Q sites back inside)) :
    AtDraw rows Q sites back inside := by
  let B := installedDraw rows Q sites back
  let g := Count.Grid.physical splitAt perm ψ sd cover r idx hb
  let c := Count.physicalBook g
  have mass := unusableMass rows Q sites back rep
  suffices activity : ∀ p z, clearIssue (runTrial rows Q sites back inside) p z →
      g.rep p (projection splitAt perm ψ sd cover r idx hb (compute secret) p z)
        (tuple splitAt perm ψ sd cover r idx hb (compute secret) p z) by
    have h := runPopulation B splitAt perm ψ sd cover r idx hb
      (compute secret) (runTrial rows Q sites back inside) grid (lostMass F T) mass
      (Count.bad c) g.rep activity (Count.catalogRare c)
      (fun p z ok => g.countAt p (deepAtPlace p (compute secret p)) z ok)
    exact ReaderAllowance.inputs B.usable (drawStars B) (drawMids B)
      (fun o i j => (runTrial rows Q sites back inside (o,i,j)).I) mass h.1 h.2
  rintro p z ⟨clear,j,first⟩
  have u : (installedDraw rows Q sites back).usable z.1 := by
    by_contra off
    exact clear.2.2 ⟨j,first.1,trialOff a Q (installedDraw rows Q sites back) inside
      (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back) z off j⟩
  have inactive := unkept (runTrial rows Q sites back inside z) first
  have keep := trialKept a Q (installedDraw rows Q sites back) inside
    (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back) z u
  change (runTrial rows Q sites back inside z).kept = _ at keep
  rw [keep] at inactive
  change ¬ (cacheMenu rows Q sites back z u).active p at inactive
  have link := links z u p j first.2.2.2.2.2.2.2 inactive
  let v := tuple splitAt perm ψ sd cover r idx hb (compute secret) p z
  change g.rep p (g.keep p (deepAtPlace p (compute secret p)) z) v
  rw [g.atKeep]
  apply Count.fromCache _ _ _ link.1 link.2
  rw [(ev.supplied z u).active] at inactive
  exact inactive

#print axioms atDrawOfGrid
end

open Physical
variable (inside : trialSites a Q ⊆ D) (hb : Bank.book ⊆ D) {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)

abbrev ReadoutGrid :=
  RunGrid (installedDraw rows Q sites back) (fun z => (u.index z).1)
    (destination (C := fun _ : PoolReadout.Basis a E => Tab D) (R := fun _ _ => Unit)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover sites) PoolReadout.raw u.index)
    hb (compute PoolReadout.secret) (runTrial rows Q sites back inside)

def ReadoutRanks (ev : CacheEvidence rows Q sites back inside (fun z => (u.index z).1)) : Prop :=
  InactiveRanks rows Q sites back inside
    (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover sites) PoolReadout.raw u.index hb PoolReadout.secret ev

theorem atReadout [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (ev : CacheEvidence rows Q sites back inside (fun z => (u.index z).1))
    (links : ReadoutRanks rows Q sites back inside hb u ev)
    (grid : ReadoutGrid rows Q sites back inside hb u) :
    AtDraw rows Q sites back inside :=
  atDrawOfGrid rows Q sites back inside
    (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover sites) PoolReadout.raw u.index hb rep PoolReadout.secret ev links grid

#print axioms atReadout
#print axioms memberRaw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
