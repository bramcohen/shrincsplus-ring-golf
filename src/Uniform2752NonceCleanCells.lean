import ReaderPosteriorTables2752
import Uniform2752CoupledDisj
import Uniform2752NonceOverlayRoot
import Uniform2752NonceVisibleInputs

/-! TagCleanOpening2752. -/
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

    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening FibTab)
open ReaderService ReaderService.VisibleDesk

variable {B : Type}

variable {I : Type} (xs : I → PaidCopy (Member F T a D R) B (Q - 6))
    (fib : B → FibTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (TagLeafProjection)

open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.DigestP (Carry)
open ReaderService.MarkCapacity

open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.Reader.PlaceLayers (cls)
open Uniform2752.Reader.ConcreteKernel (cleanTab spliceMsg msgCoordinates)
open TopReplay (normalized mixed keptScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
attribute [local irreducible] classifyQuery

theorem clean_cell (y : Tables D) (q : Query)
    (kind : Physical.chainKind (classifyQuery q) ∨ Physical.treeKind (classifyQuery q)) :
    extend D ∅ (cleanTab y) q = extend D ∅ y q := by
  have tag := (Physical.class_cell (q := q) kind).2
  have low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 :=
    tag.elim (fun l => .inl l.1) (fun r => .inr r.1)
  have ne : q.2.toNat % 256 ≠ 3 := by omega
  have out : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
    rintro ⟨r,_,rfl⟩
    simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound,ring_low] at low
    omega
  by_cases hq : q ∈ D
  · simp only [extend,dif_pos hq,cleanTab,if_neg ne,Uniform2752.Reader.PM.mask,if_neg out]
  · simp only [extend,dif_neg hq]

theorem clean_mixed (raw : RawTable) (y : Tables D) :
    mixed raw (extend D ∅ (cleanTab y)) = mixed raw (extend D ∅ y) := by
  funext q
  unfold mixed UpperWalk.mix
  cases ck : cls q with
  | none => rfl
  | some k =>
    have kind : Physical.chainKind (classifyQuery q) := by
      unfold cls at ck
      cases e : classifyQuery q <;> rw [e] at ck <;> first | trivial | contradiction
    exact clean_cell y q (.inl kind)

#print axioms clean_cell
#print axioms clean_mixed
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
