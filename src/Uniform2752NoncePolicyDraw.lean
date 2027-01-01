import Uniform2752NonceReleaseColumns

/-! NoncePolicyDraw2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


variable (inside : trialSites a Q ⊆ D)
    (policy : RawTable → History size → Query → Bool)

def withPolicy : DirectData (Member F T a D R) :=
  { d with release := fun t => policy t.val.2.1.1 }

theorem roomWithPolicy :
    Room (directRows (withPolicy d policy) hb) Q sites ↔
      Room (directRows d hb) Q sites :=
  room_iff_of_columns Q sites (directRows (withPolicy d policy) hb) (directRows d hb)
    (releaseMask d hb Q sites (fun t => policy t.val.2.1.1))
    (releaseFixedTable d hb Q sites (fun t => policy t.val.2.1.1))

theorem policyUpper {E : Type} [Fintype E]
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (u : PoolReadout (installedDraw
      (directRows (winnerOrdered input (withPolicy d policy) f hb Q) hb) Q sites back) a sites E) :
    let W := winnerOrdered input (withPolicy d policy) f hb Q
    UpperRows (directRows W hb) Q sites back (fun z => (u.index z).1)
      (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c))) := by
  intro W
  let rs := directRows W hb
  let b := fun z => (u.index z).1
  let L := fun c : PoolReadout.Basis a E => policy (PoolReadout.raw c)
  apply fromColumns rs Q sites back b hb PoolReadout.raw L
  apply beforeSource (directSource W) hb Q sites back b PoolReadout.raw L
  intro z ok t
  have h := directRaw W hb Q sites back u z ok
  exact ⟨h,congrArg policy h⟩

theorem policyDraw [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D)
    (room : Room (directRows (orderedData d (offerInputs input f)) hb) Q sites) :
    let W := winnerOrdered input (withPolicy d policy) f hb Q
    let rs := directRows W hb
    ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
      ∃ u : PoolReadout (installedDraw rs Q sites b) a sites (Replicas rs Q sites),
        Nonempty (∀ i j, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Physical
          (installedDraw rs Q sites b) a installationSeed sites i j) ∧
        DirectAgreement W hb Q sites b inside u ∧
        UpperRows rs Q sites b (fun z => (u.index z).1)
          (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c))) ∧
        AtDraw rs Q sites b inside := by
  intro W rs
  have cap := (roomWithPolicy (orderedData d (offerInputs input f)) hb Q sites policy).mpr room
  have ready := (winnerRoom_iff input (withPolicy d policy) f hb Q sites).mpr cap
  obtain ⟨b,u,phys,agree,_⟩ :=
    winnerRoom input (withPolicy d policy) f hb Q sites inside rep messages ready
  have upper := policyUpper input d f hb Q sites policy b u
  exact ⟨b,u,phys,agree,upper,
    winnerAtDraw input (withPolicy d policy) f hb Q sites b inside rep messages u _ agree upper⟩

#print axioms roomWithPolicy
#print axioms policyUpper
#print axioms policyDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
