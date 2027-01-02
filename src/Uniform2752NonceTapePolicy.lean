import Uniform2752NoncePolicyDraw
import Uniform2752NoncePoolFields

/-! NonceTapePolicy2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg Coins)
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
    (policy : RawTable → Coins → History size → Query → Bool)

def withTapePolicy : DirectData (Member F T a D R) :=
  { d with release := fun t => policy t.val.2.1.1 (coinAt T a D R t.val) }

theorem roomWithTapePolicy :
    Room (directRows (withTapePolicy d policy) hb) Q sites ↔
      Room (directRows d hb) Q sites :=
  room_iff_of_columns Q sites (directRows (withTapePolicy d policy) hb) (directRows d hb)
    (releaseMask d hb Q sites (fun t => policy t.val.2.1.1 (coinAt T a D R t.val)))
    (releaseFixedTable d hb Q sites (fun t => policy t.val.2.1.1 (coinAt T a D R t.val)))

/-- A tape policy, accepted predicate and paid catalog preserve the room
of the placed columns for the same ordered offers. -/
theorem roomWithTapePolicyAndAccepted
    (accepted : Member F T a D R → P → Prop)
    (room : Room (directRows (orderedData d f) hb) Q sites) :
    Room (directRows (paidOrderedData
      { withTapePolicy d policy with accepted := accepted } f hb Q) hb) Q sites := by
  let W := paidOrderedData { withTapePolicy d policy with accepted := accepted } f hb Q
  let O := withTapePolicy (orderedData d f) policy
  have hRoom : Room (directRows O hb) Q sites :=
    (roomWithTapePolicy (orderedData d f) hb Q sites policy).mpr room
  refine (room_iff_of_columns Q sites (directRows W hb) (directRows O hb) ?_ ?_).mpr hRoom
  all_goals
    intro i j t
    funext q
    rfl

theorem tapePolicyUpper {E : Type} [Fintype E]
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (u : PoolReadout (installedDraw
      (directRows (winnerOrdered input (withTapePolicy d policy) f hb Q) hb) Q sites back) a sites E) :
    let W := winnerOrdered input (withTapePolicy d policy) f hb Q
    UpperRows (directRows W hb) Q sites back (fun z => (u.index z).1)
      (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c) (PoolReadout.tape c))) := by
  intro W
  let rs := directRows W hb
  let b := fun z => (u.index z).1
  let L := fun c : PoolReadout.Basis a E => policy (PoolReadout.raw c) (PoolReadout.tape c)
  apply fromColumns rs Q sites back b hb PoolReadout.raw L
  apply beforeSource (directSource W) hb Q sites back b PoolReadout.raw L
  intro z ok t
  have h := directRaw W hb Q sites back u z ok
  have coins : coinAt T a D R t.val = PoolReadout.tape (u.index z).1 :=
    (memberTape rs Q sites back z ok).trans (u.tapeAt z)
  refine ⟨h,?_⟩
  change policy t.val.2.1.1 (coinAt T a D R t.val) =
    policy (PoolReadout.raw (u.index z).1) (PoolReadout.tape (u.index z).1)
  have raw : t.val.2.1.1 = PoolReadout.raw (u.index z).1 := h
  rw [raw,coins]

theorem tapePolicyDraw [Nonempty R] {keys : ProbComp J} (rep : T.Represents keys)
    (messages : ∀ r m, msg r m ∈ D)
    (room : Room (directRows (orderedData d (offerInputs input f)) hb) Q sites) :
    let W := winnerOrdered input (withTapePolicy d policy) f hb Q
    let rs := directRows W hb
    ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
      ∃ u : PoolReadout (installedDraw rs Q sites b) a sites (Replicas rs Q sites),
        Nonempty (∀ i j, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Physical
          (installedDraw rs Q sites b) a installationSeed sites i j) ∧
        DirectAgreement W hb Q sites b inside u ∧
        UpperRows rs Q sites b (fun z => (u.index z).1)
          (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c) (PoolReadout.tape c))) ∧
        AtDraw rs Q sites b inside := by
  intro W rs
  have cap := (roomWithTapePolicy (orderedData d (offerInputs input f)) hb Q sites policy).mpr room
  have ready := (winnerRoom_iff input (withTapePolicy d policy) f hb Q sites).mpr cap
  obtain ⟨b,u,phys,agree,_⟩ :=
    winnerRoom input (withTapePolicy d policy) f hb Q sites inside rep messages ready
  have upper := tapePolicyUpper input d f hb Q sites policy b u
  exact ⟨b,u,phys,agree,upper,
    winnerAtDraw input (withTapePolicy d policy) f hb Q sites b inside rep messages u _ agree upper⟩

#print axioms roomWithTapePolicy
#print axioms roomWithTapePolicyAndAccepted
#print axioms tapePolicyUpper
#print axioms tapePolicyDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
