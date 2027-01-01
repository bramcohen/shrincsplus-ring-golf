import Uniform2752NonceWinnerColumns

/-! NonceWinnerColumns2752. -/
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


/-- NoncePolicyDraw2752. The supply side is independent of both plans. -/
theorem room_iff_of_columns
    (r s : Member F T a D R → SignedRow Supplier.Var)
    (mask : ∀ i j t, (plan (compiled r Q) sites).mask i j D t =
      (plan (compiled s Q) sites).mask i j D t)
    (fixed : ∀ i j t, (plan (compiled r Q) sites).fixedTable i j D t =
      (plan (compiled s Q) sites).fixedTable i j D t) :
    Room r Q sites ↔ Room s Q sites := by
  let W := plan (compiled r Q) sites
  let O := plan (compiled s Q) sites
  have eq (i j : Half) :
      W.placed (N := Q-6) (D := D) i j = O.placed (N := Q-6) (D := D) i j := by
    funext x
    rw [W.overlay_eq,O.overlay_eq]
    exact congrArg₂ (fun mask table => overlay mask table x.val.2.1)
      (mask i j ⟨x.val.1,x.property⟩)
      (fixed i j ⟨x.val.1,x.property⟩)
  let count (y : Short2755.Primary.RootGame.Alias29.External.Projection.Coins × Tables D)
      (placed : {x : LocalPool (Rows T a D R) D (Q-6) // active (eligible F T a D R) x} → Tables D) :=
    Fintype.card {x : {w : LocalPool (Rows T a D R) D (Q-6) // active (eligible F T a D R) w} //
      (coinAt T a D R x.val.1, placed x) = y}
  constructor
  · intro h i j y
    exact Nat.le_trans (congrArg (count y) (eq i j).symm).le (h i j y)
  · intro h i j y
    exact Nat.le_trans (congrArg (count y) (eq i j)).le (h i j y)

#print axioms room_iff_of_columns

theorem winnerRoom_iff :
    Room (directRows (winnerOrdered input d f hb Q) hb) Q sites ↔
    Room (directRows (orderedData d (offerInputs input f)) hb) Q sites :=
  room_iff_of_columns Q sites (directRows (winnerOrdered input d f hb Q) hb)
    (directRows (orderedData d (offerInputs input f)) hb) (winnerMask input d f hb Q sites)
    (winnerFixedTable input d f hb Q sites)

theorem winnerRoomOfOrdered
    (cache : d.cache = (orderedData d (offerInputs input f)).cache)
    (exam : d.quarterExam = (orderedData d (offerInputs input f)).quarterExam)
    (room : Room (directRows d hb) Q sites) :
    Room (directRows (winnerOrdered input d f hb Q) hb) Q sites := by
  apply (winnerRoom_iff input d f hb Q sites).mpr
  rw [orderedData_eq input d f cache exam]
  exact room

#print axioms winnerRoom_iff
#print axioms winnerRoomOfOrdered
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
