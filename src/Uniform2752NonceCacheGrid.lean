import Uniform2752NonceCacheLocal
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

def cacheGrid (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (table : carrier rows Q sites × Half × Half → Tab D) (secret : C → SecretKey)
    (dest : ∀ y, table y = lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (coins : ∀ y z, base y = base z →
      (installedDraw rows Q sites back).coins y.1 = (installedDraw rows Q sites back).coins z.1)
    (locality : CacheLocal rows Q sites back inside base)
    (data : IssuedEvidence rows Q sites back inside) :
    RunGrid (installedDraw rows Q sites back) base table hb (compute secret)
      (runTrial rows Q sites back inside) := by
  let B := installedDraw rows Q sites back
  let tr := runTrial rows Q sites back inside
  by_cases ex : ∃ w : carrier rows Q sites × Half × Half, B.usable w.1
  · have h := menuOfCache rows Q sites back inside base locality ex.choose ex.choose_spec
    let f := h.choose
    exact runGrid rows Q sites back inside hb messages top base table secret dest keyAt coins
      (menuRecipe secret f)
      (recorded rows Q sites back inside base secret f keyAt hb messages h.choose_spec) data
  have eq := funext dest
  subst table
  let keep := retained rows Q sites back
  refine ⟨fun _ => rfl,actualCommon a Q B inside keep base hb (compute secret) ?_,?_,?_,
    fun z u => False.elim (ex ⟨z,u⟩),packetPlace,fun z u => False.elim (ex ⟨z,u⟩)⟩
  · intro y z same
    exact ⟨(keyAt y).symm.trans ((congrArg secret same).trans (keyAt z)),coins y z same⟩
  · intro y j p clear _
    exact installedPay (tr y) rfl rfl clear p _ j
  · intro z p v src
    obtain ⟨y,j,old,_⟩ := src.2
    exact False.elim (ex ⟨y,sourceUsable B tr (trialOff a Q B inside (drawKey B) keep) v old⟩)

#print axioms cacheGrid
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
