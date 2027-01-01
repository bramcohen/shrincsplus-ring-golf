import SignLogS11Miss2752
import SignLogBootComplete2752
import ReaderWriterReceipt2752
import ReaderInstalledCompiled2752
import ReaderInstalledIssued2752
import Uniform2752NonceRecipe

/-! The generated trial on the same destination as the marked family.
ReaderInstalledProducer2752 §13.1. -/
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
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss)

theorem activeTop {w : Trial Empty} {t : ℕ} {p : Node × Node}
    (act : w.Active t) (sign : IsSign w.p w.tree w.x t)
    (eq : (evalWithAnswerFn w.h (Top.root Top.scanFull w.sk)).getD (0,0) = p) :
    evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some p := by
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,_⟩ := act m k es rel node
  cases top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) with
  | none =>
    obtain ⟨T,_,_,_,run,halt,_,_,_⟩ := from_result physicalBootGoal out
    obtain ⟨t,arr,pc,bad⟩ := outerMiss w.sk m w.h top
    have miss : Issued.Path w.h im True (fun _ => False) t := SignerLog.CapIssue.miss pc bad
    exact ((arr.peel run halt).halt_post halt miss fun _ e => e.elim).elim
  | some pair =>
    rw [top] at eq
    exact congrArg some (show pair = p from eq)

#print axioms activeTop

variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

theorem gateFields (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half) :
    let u := indexAt rows Q sites back ω
    let h := extend D ∅ (MemberTab.tab u)
    let d := (compiled rows Q u).menu
    let G := (installedDraw rows Q sites back).gate ω i j
    G.M = d.M h ∧ G.hid = d.hidden ∧ G.U = d.upper h := ⟨rfl,rfl,rfl⟩

variable (inside : trialSites a Q ⊆ D)
    (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)

/-- Member-level `IssuedAt` evidence on `selector = none` across all usable grid triples
(replaces the retired `PriorNode` / `PriorEvidence` route, `ReturnAgreement2752.md §3.1`). -/
def IssuedEvidence : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half)
    (u : (installedDraw rows Q sites back).usable z.1),
    let ω : {o // (installedDraw rows Q sites back).usable o} := ⟨z.1, u⟩
    let mem := indexAt rows Q sites back ω
    let r := (rows mem).signing
    let d := (compiled rows Q mem).menu
    let h := extend D ∅ (MemberTab.tab mem)
    let w := runTrial rows Q sites back inside z
    r.selector = none ∧
    ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t → r.IssuedAt d h w t

include hb messages top in
theorem advance (data : IssuedEvidence rows Q sites back inside)
    (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1) :
    let w := runTrial rows Q sites back inside z
    ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t → w.Agree (t+1) := by
  intro w t lt ag act sign
  let ω : {o // (installedDraw rows Q sites back).usable o} := ⟨z.1,u⟩
  have scan := top ω z.2.1 z.2.2
  have x := runMatch rows Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have hd := data z u
  exact x.issue_advance hd.1 (hd.2 t lt ag act sign) ag act sign

include messages top in
def runGrid {C : Type} (base : carrier rows Q sites × Half × Half → C)
    (table : carrier rows Q sites × Half × Half → Tab D) (secret : C → SecretKey)
    (dest : ∀ y, table y = lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (base y) = key y.2.1 y.2.2)
    (coins : ∀ y z, base y = base z →
      (installedDraw rows Q sites back).coins y.1 = (installedDraw rows Q sites back).coins z.1)
    (recipe : Recipe C V)
    (book : Recorded (installedDraw rows Q sites back) base (runTrial rows Q sites back inside) recipe)
    (data : IssuedEvidence rows Q sites back inside) :
    RunGrid (installedDraw rows Q sites back) base table hb (compute secret)
      (runTrial rows Q sites back inside) := by
  have eq := funext dest
  subst table
  let B := installedDraw rows Q sites back
  let tr := runTrial rows Q sites back inside
  let keep := retained rows Q sites back
  refine assembleGrid B base (lastTableAt B) secret tr hb
    (trace (compiled rows Q) sites (Q-6) back tr (fun _ => rfl))
    (trialOff a Q B inside (drawKey B) keep) (fun _ => rfl) keyAt
    (actualCommon a Q B inside keep base hb (compute secret) ?_)
    (fun _ => rfl) (fun y u => grid rows Q sites back ⟨y.1,u⟩ y.2.1 y.2.2 inside hb (top _ _ _))
    (fun c => hb (Bank.included (show (deepQuery c).1 = 0 from rfl))) messages recipe book
    (advance rows Q sites back inside hb messages top data)
  intro y z same
  exact ⟨(keyAt y).symm.trans ((congrArg secret same).trans (keyAt z)),coins y z same⟩

#print axioms gateFields
#print axioms advance
#print axioms runGrid
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
