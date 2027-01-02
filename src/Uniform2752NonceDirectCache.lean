import Uniform2752NonceAtDraw
import Uniform2752NonceTopInstalled
import Uniform2752NoncePoolRaw
import Uniform2752NonceVectorSource
import Uniform2752NonceGrantHide
import Uniform2752NonceDirectGate

/-! Install the supplied cache once, before expansion (trimmed K0 port from 2e6279743a
lines 1–145 with `MemberTab` threading, omitting `AtDraw`). -/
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

open ReaderService (TicketRow)
open Uniform2754.Calls.Wire (Ring)

structure DirectData (M : Type) where
  row : M → SignedRow Supplier.Var
  cache : M → Supplier.Cache
  quarterExam : M → Ring → Prop
  profile : P → Fin 3
  cap : ℕ → ℕ
  release : M → History size → Query → Bool
  catalog : M → TicketRow.Table
  accepted : M → P → Prop

section
variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
variable [MemberTab (Member F T a D R) D]

def pinnedRow (t : Member F T a D R) : SignedRow Supplier.Var :=
  let r := d.row t
  let m := r.input
  {r with input := {m with
    recorded := fun q => (m.recorded q ∨ DirectGate.Direct q) ∨ extraRecorded (d.cache t) q
    fixed := fun q => m.fixed q ∨ DirectGate.Direct q
    examined := fun x => m.examined x ∨ d.quarterExam t x}}

def directSource (t : Member F T a D R) : MenuSource :=
  let r := scanInput (pinnedRow d) t
  { cache := d.cache t
    profile := d.profile
    cap := d.cap
    hide := grantHide d.profile d.cap (ordinaryHash t)
    row := {r with signing :=
      {r.signing with selector := none, rows := d.catalog t, accepted := d.accepted t}}
    raw := t.val.2.1.1
    release := d.release t }

abbrev directRows := sourceRows (directSource d) hb

variable (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

theorem directFixed (t : Member F T a D R) :
    DirectGate.Fixed (compiled (directRows d hb) Q t).menu :=
  fun _ h => ⟨.inl (.inr h),.inl (.inl (.inr h))⟩

/-- A direct query reads its member's word on the installed suffix table. -/
theorem directRead
    (ω : {w // (installedDraw (directRows d hb) Q sites back).usable w}) (i j : Half)
    {q : Query} (direct : DirectGate.Direct q) :
    let rs := directRows d hb
    let B := installedDraw rs Q sites back
    extend D ∅ (B.lastTable ω.val i j) q = ordinaryHash (indexAt rs Q sites back ω) q := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let t := indexAt rs Q sites back ω
  have attached : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q - 6) back ω i j
  exact DirectGate.read attached (lastKeeps B ω i j) hb (directFixed d hb Q t) direct

theorem directOptional
    (ω : {w // (installedDraw (directRows d hb) Q sites back).usable w}) (i j : Half) :
    evalWithAnswerFn (extend D ∅ ((installedDraw (directRows d hb) Q sites back).lastTable
      ω.val i j)) (Top.root Top.scanFull (key i j)) =
      memberScan (indexAt (directRows d hb) Q sites back ω) := by
  let rs := directRows d hb
  let t := indexAt rs Q sites back ω
  let B := installedDraw rs Q sites back
  have a : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω i j
  exact TopReplay.optional a (lastKeeps B ω i j) hb
    (installedCoeff rs Q sites back ω i j) rfl
    (fun _ mem => ⟨.inl (.inr mem),.inl (.inr mem)⟩)

theorem directScan
    (ω : {w // (installedDraw (directRows d hb) Q sites back).usable w}) (i j : Half) :
    scanAt (directRows d hb) Q sites back ω i j :=
  congrArg (fun x : Option (Node × Node) => x.getD (0,0))
    (directOptional d hb Q sites back ω i j)

variable (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

theorem directRaw (z : carrier (directRows d hb) Q sites × Half × Half)
    (ok : (installedDraw (directRows d hb) Q sites back).usable z.1) :
    (directSource d (indexAt (directRows d hb) Q sites back ⟨z.1,ok⟩)).raw =
      PoolReadout.raw (u.index z).1 :=
  memberRaw (directRows d hb) Q sites back u z ok

def DirectAgreement : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  ∀ (y z : carrier rs Q sites × Half × Half) (uy : B.usable y.1) (uz : B.usable z.1)
    (p : P), (u.index y).1 = (u.index z).1 →
    (∀ q ∈ D, Away p q → (tr y).h q = (tr z).h q) →
    let s := indexAt rs Q sites back ⟨y.1,uy⟩
    let t := indexAt rs Q sites back ⟨z.1,uz⟩
    ∀ r, r ≠ p → (d.cache s).active r →
      Supplier.Agrees r (d.cache s) (d.cache t) (directSource d s).hide (directSource d t).hide

def directCache (ok : DirectAgreement d hb Q sites back inside u) :
    CacheEvidence (directRows d hb) Q sites back inside (fun z => (u.index z).1) where
  cache := d.cache
  hide t := (directSource d t).hide
  profile _ := d.profile
  cap _ := d.cap
  agree := ok
  supplied := by
    intro z good
    let t := indexAt (directRows d hb) Q sites back ⟨z.1,good⟩
    exact (directSource d t).supplied hb (MemberTab.tab t)

/-- The two producer facts of NonceReadoutRanks2752. -/
def InactiveOffers : Prop :=
  let rs := directRows d hb
  ∀ (z : carrier rs Q sites × Half × Half)
    (ok : (installedDraw rs Q sites back).usable z.1) (p : P),
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let w := runTrial rs Q sites back inside z
    ¬ (rs t).menu.active p → Offered w.sk w.h p → (d.cache t).success p

open Physical in
theorem directRanks [Fintype E] (ok : DirectAgreement d hb Q sites back inside u)
    (offers : InactiveOffers d hb Q sites back inside)
    (extract : ∀ t p, (d.cache t).success p →
      Count.Extracts (d.cache t) p (ordinaryVector (directRows d hb) t p)) :
    ReadoutRanks (directRows d hb) Q sites back inside hb u
      (directCache d hb Q sites back inside u ok) := by
  refine ranksOfOffer (directRows d hb) Q sites back inside
    (A := fun _ : PoolReadout.Basis a E => Tab D) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover sites) PoolReadout.raw u.index hb PoolReadout.secret
    u.destinationAt u.secretAt (directCache d hb Q sites back inside u ok) ?_ ?_
  · intro t p off r pos low
    exact Or.inr ⟨p,off,r,pos,low,rfl⟩
  · intro z good p t w off out _
    have yes := offers z good p off out
    exact ⟨yes,extract t p yes⟩

#print axioms directRanks

#print axioms directFixed
#print axioms directRead
#print axioms directOptional
#print axioms directScan
#print axioms directRaw
#print axioms directCache
end

open PopulationScope
variable [Nonempty R] {keys : ProbComp J} (Q : ℕ) [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (d : DirectData (Member F T a (domain a Q) R))
    (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows d (bank a Q)) Q (sites a Q) b) a (sites a Q) E)

theorem directPopulation (rep : T.Represents keys)
    (ok : DirectAgreement d (bank a Q) Q (sites a Q) b (trials a Q) u)
    (links : ReadoutRanks (directRows d (bank a Q)) Q (sites a Q) b (trials a Q) (bank a Q) u
      (directCache d (bank a Q) Q (sites a Q) b (trials a Q) u ok))
    (grid : ReadoutGrid (directRows d (bank a Q)) Q (sites a Q) b (trials a Q) (bank a Q) u) :
    AtDraw (directRows d (bank a Q)) Q (sites a Q) b (trials a Q) :=
  atReadout (directRows d (bank a Q)) Q (sites a Q) b (trials a Q) (bank a Q) u rep
    (directCache d (bank a Q) Q (sites a Q) b (trials a Q) u ok) links grid

#print axioms directPopulation

end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
