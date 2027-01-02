import Uniform2752NoncePoolRaw

/-! The base rules are applied before any secret-key column is chosen. See NonceCount2752.md. -/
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

structure BaseRules where
  profile : P → Fin 3
  cap : ℕ → ℕ
  release : History size → Query → Bool

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
variable [MemberTab (Member F T a D R) D]
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


def poolInput (t : Member F T a D R) : MenuSource :=
  let k := rules t.val.2.1.1 (coinAt T a D R t.val)
  { cache := (ordinaryVector rows t).reads.requests.cache
    profile := k.profile
    cap := k.cap
    hide := grantHide k.profile k.cap (ordinaryHash t)
    row := rows t
    raw := t.val.2.1.1
    release := k.release }

def poolRows := sourceRows (grantSource (poolInput rows rules)) hb

def TraceReady : Prop :=
  ∀ t p, (ordinaryVector rows t).reads.requests.cache.active p →
    Certified (ordinaryVector rows t) p

open PoolReadout (Basis raw tape)
def baseRules {E : Type} (b : Basis a E) := rules (raw b) (tape b)

theorem memberTape (z : carrier rows Q sites × Half × Half)
    (ok : (installedDraw rows Q sites back).usable z.1) :
    coinAt T a D R (indexAt rows Q sites back ⟨z.1,ok⟩).val =
      (installedDraw rows Q sites back).coins z.1 := rfl

def poolFields {E : Type}
    (u : PoolReadout (installedDraw (poolRows rows rules hb) Q sites back) a sites E)
    (traceOK : TraceReady rows) :
    GrantData (poolInput rows rules) hb Q sites back (fun z => (u.index z).1)
      raw (fun b => (baseRules rules b).release) where
  profile b := (baseRules rules b).profile
  cap b := (baseRules rules b).cap
  trace := traceOK
  fields := by
    intro z ok
    let rs := poolRows rows rules hb
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let b := (u.index z).1
    have r : t.val.2.1.1 = raw b := memberRaw rs Q sites back u z ok
    have c : coinAt T a D R t.val = tape b :=
      (memberTape rs Q sites back z ok).trans (u.tapeAt z)
    have e : rules t.val.2.1.1 (coinAt T a D R t.val) = baseRules rules b := by
      rw [r,c]
      rfl
    exact ⟨r,congrArg BaseRules.release e,congrArg BaseRules.profile e,congrArg BaseRules.cap e⟩

#print axioms memberTape
#print axioms poolFields
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
