import Uniform2752NonceVisibleProjection
import Uniform2752NonceJointBids
import Uniform2752ReaderInputs2752

/-! PaidProjection2752. See docs/reduction/PaidProjection2752.md. -/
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

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (TagLeafProjection)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)

variable (fib : B → FibTab) (carry : B → Carry point2752)
    (coins : B → Coins) (pk : B → PublicKey)
    (frontTape : I → Tp (min 4 (Q - 2)))

/-- One response family must pass both the path and price tests. -/
theorem paidProjection_iff (need : I → Prop) (cost : I → ℚ) :
    (∃ V : TagLeafProjection B,
      V.carry = carry ∧ V.coins = coins ∧ V.pk = pk ∧
      (∀ b, (V.desk b).selector = fib b ∧ Priced (V.desk b).quote) ∧
      (∀ i, let c := paidCopy d hb Q (xs i)
            c.Matches (V.desk c.tag) ∧ ∀ j ≤ Q - 6,
              Run (c.target (V.desk c.tag)) c.tree Desk.labels j = c.path j) ∧
      ReaderLeaf.fitsBids (fun k => (V.desk k.1).bid k.2.1 k.2.2) ∧
      ReaderLeaf.pays (machinePrograms images2752) a (Q - 2)
        (fun i => (xs i).tag) (fun i => (xs i).game) (paidAtom Q xs frontTape) cost V.leaf ∧
      ReaderLeaf.marks (machinePrograms images2752) a (Q - 2)
        (fun i => (xs i).tag) (fun i => (xs i).game) (paidAtom Q xs frontTape) need V.leaf) ↔
    ∃ P : B → ReaderLeaf,
      (∀ b, (P b).carry = carry b ∧ (P b).coins = coins b ∧ (P b).pk = pk b) ∧
      panelAgreement d hb Q xs fib P ∧
      ∃ r, ReaderLeaf.rowTest (machinePrograms images2752) a (Q - 2) P
        (fun i => (xs i).tag) (fun i => (xs i).game)
        (paidAtom Q xs frontTape) need r cost := by
  have joint := fun P : B → ReaderLeaf =>
    ReaderLeaf.joint_bids_iff (machinePrograms images2752) a (Q - 2) P
      (fun i => (xs i).tag) (fun i => (xs i).game) (paidAtom Q xs frontTape) need cost
  constructor
  · rintro ⟨V, hc, hw, hk, desk, paths, fit, fee, hit⟩
    refine ⟨V.leaf, fun b => ⟨congrFun hc b, congrFun hw b, congrFun hk b⟩,
      ⟨fun b => (desk b).1, fun i => (paths i).1⟩, (joint V.leaf).mp ?_⟩
    exact ⟨fun k => (V.desk k.1).bid k.2.1 k.2.2, fit, fee, hit⟩
  · rintro ⟨P, fields, agree, rows⟩
    obtain ⟨A, fit, fee, hit⟩ := (joint P).mpr rows
    exact ⟨projected P A, funext (fun b => (fields b).1),
      funext (fun b => (fields b).2.1), funext (fun b => (fields b).2.2),
      fun b => ⟨agree.1 b, ReaderLeaf.bid_priced P A fit b⟩,
      projected_paths d hb Q xs fib P agree A, fit, fee, hit⟩

#print axioms paidProjection_iff
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
