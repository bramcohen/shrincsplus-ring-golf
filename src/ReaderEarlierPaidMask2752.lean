import ReaderOrderedActivePrefix2752
import ReaderCanonicalUpperChain2752
import ReaderInstalledMaskTests2752
import Uniform2752NonceObservedOffer

/-! The actual earlier paid search rejects under the installed mask. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Uniform2752.Reader.Prep.Measure.Owner (first)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem noFocusedExit_of_noOffer {x : Paid} {d w u b : MachineState} {g : Hash}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (launch : Launch x d w) (cut : Payment.RingCut x d w u) (offered : ¬ HasOffer x)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h = vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p q → g q = x.h q) :
    ¬ first _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit g b := by
  have ready := cut.facts.2.1
  obtain ⟨s,a,b₀,f,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨i,j,_,_,left,_,alt⟩ := f.receipts launch ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨retry,eq⟩,_⟩
  · exact (offered ⟨q,i,d,w,u,s,a,b₀,launch,cut,f,n,m,pre,post,sel⟩).elim
  · subst k
    exact f.mixedZero (g := g) launch rows left.1 retry start high same agree

#print axioms noFocusedExit_of_noOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch LocalSeek HasOffer noFocusedExit_of_noOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (chain)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.Reuse.Mask (layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows (Uo₀ decisions ownerExitAt rejectedAt_decisions)
open _root_.Uniform2752.Reader.FocusedOwner (E focus)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (extend first)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory (acceptedAt)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (RingBackground)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3500000

def paidOwnerHash {D : Finset Query} (p : Place) (Y : D → Ans) : Hash :=
  extend p (focus E p (fun j => Y ((layoutDeep D).leaf.block p j)))

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (Y : D → Ans)
    {x : Paid} {raw : RawTable} {H : Hash} {d w : MachineState}

local notation "base" => paidBase hb input
local notation "carry" => ((Uo₀ hb base).t x.p Y).2
local notation "start" => focusedEntry input x.p carry

theorem blockedPaidRejected (launch : Launch x d w) (arrived : Arrived x.t x.h w)
    (bg : RingBackground raw H x) (table : CanonicalUpperTable hb raw H x Y) (offered : ¬ HasOffer x)
    (seek : LocalSeek x.p carry.val start) (high : _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) start)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) (paidOwnerHash x.p Y))
    (agree : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p q → paidOwnerHash x.p Y q = x.h q) :
    ¬ acceptedAt (decisions hb base Y) x.p := by
  apply (rejectedAt_decisions hb base x.p Y).mpr
  rcases chain launch arrived with ⟨l,t,zero⟩ | ⟨v,cut⟩
  · have off := (canonicalUpperZero hb Y input launch bg table zero).1
    cases l with
    | ht2 => exact .inl off
    | ht1 => exact .inr (.inl off)
    | ht0 => exact .inr (.inr (.inl off))
  · have carryEq := (canonicalOwnerCarry hb Y input launch bg table cut).2.2.2.2
    have ready : LocalSeek x.p
        (Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result x .ht0).2.2 start := by
      rwa [← carryEq]
    have off := noFocusedExit_of_noOffer launch cut offered ready high same agree
    exact .inr (.inr (.inr off))

#print axioms blockedPaidRejected
end
end Uniform2752.Reader.PaidCylinder

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open Count (physicalZeros vectorAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

theorem directInactiveVectorAtDraw
    {J Z R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) :
    let rs := directRows d hb
    let B := installedDraw rs Q sites back
    ∀ (z : carrier rs Q sites × Half × Half) (ok : B.usable z.1) (p : P),
      let t := indexAt rs Q sites back ⟨z.1,ok⟩
      let w := runTrial rs Q sites back inside z
      ¬ (rs t).menu.active p →
      vectorAt p (physicalZeros w.sk w.h p) w.h =
        vectorAt p (ordinaryZeros (rs t).seed (ordinaryHash t) p) (ordinaryHash t) := by
  intro rs B z ok p t w off
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  have attach : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      w.sk (B.gate ω z.2.1 z.2.2) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps (B.gate ω z.2.1 z.2.2) D w.h := lastKeeps B ω z.2.1 z.2.2
  have inactive : ¬ (compiled rs Q t).menu.active p := off
  have record : RecordsLeaf (compiled rs Q t).menu p :=
    fun a pos low => Or.inr ⟨p,off,a,pos,low,rfl⟩
  exact inactiveVector attach keep hb inactive record

#print axioms directInactiveVectorAtDraw
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
