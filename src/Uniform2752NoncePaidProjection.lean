import Uniform2752NonceVisibleSupport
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
open _root_.Uniform2752.Reader.SourceObservation (joinTape)

variable (fib : B → FibTab) (carry : B → Carry point2752)
    (coins : B → Coins) (pk : B → PublicKey)
    (frontTape : I → Tp (min 4 (Q - 2)))

def paidObservation (i : I) : ReaderAtom (Q - 2) :=
  ((xs i).head.1, (xs i).head.2, joinTape Q (frontTape i) (xs i).suffix)

/-- Fix the visible responses before testing the prices of any bids. -/
def visibleProjection (tests : Tests (fun i => paidCopy d hb Q (xs i)) fib) :
    TagLeafProjection B :=
  ⟨carry, coins, pk, Classical.choose
    (sufficient (fun i => paidCopy d hb Q (xs i)) fib (fun _ _ _ => silentBid 0) tests)⟩

/-- The same installed projection supports all paths, fees and marks. -/
theorem paidProjection
    (tests : Tests (fun i => paidCopy d hb Q (xs i)) fib)
    (need : I → Prop) (cost : I → ℚ)
    (rows : let P := visibleProjection d hb Q xs fib carry coins pk tests
            ∃ r, ReaderLeaf.rowTest (machinePrograms images2752) a (Q - 2) P.leaf
              (fun i => (xs i).tag) (fun i => (xs i).game)
              (paidObservation Q xs frontTape) need r cost) :
    ∃ P : TagLeafProjection B,
      P.carry = carry ∧ P.coins = coins ∧ P.pk = pk ∧
      (∀ b, (P.desk b).selector = fib b ∧ Priced (P.desk b).quote) ∧
      (∀ i, let c := paidCopy d hb Q (xs i)
            c.Matches (P.desk c.tag) ∧ ∀ j ≤ Q - 6,
              Run (c.target (P.desk c.tag)) c.tree Desk.labels j = c.path j) ∧
      ReaderLeaf.pays (machinePrograms images2752) a (Q - 2)
        (fun i => (xs i).tag) (fun i => (xs i).game) (paidObservation Q xs frontTape) cost P.leaf ∧
      ReaderLeaf.marks (machinePrograms images2752) a (Q - 2)
        (fun i => (xs i).tag) (fun i => (xs i).game) (paidObservation Q xs frontTape) need P.leaf := by
  let C := fun i => paidCopy d hb Q (xs i)
  let P := visibleProjection d hb Q xs fib carry coins pk tests
  have replies := Classical.choose_spec (sufficient C fib (fun _ _ _ => silentBid 0) tests)
  obtain ⟨r, ok⟩ := rows
  obtain ⟨A, fit, fee, hit⟩ := ReaderLeaf.sufficient_rows (machinePrograms images2752)
    a (Q - 2) P.leaf (fun i => (xs i).tag) (fun i => (xs i).game)
    (paidObservation Q xs frontTape) need r cost ok
  let V : TagLeafProjection B :=
    ⟨carry, coins, pk, fun b => (ReaderLeaf.bidding P.leaf A b).desk⟩
  refine ⟨V, rfl, rfl, rfl, fun b => ⟨replies.1 b, ReaderLeaf.bid_priced P.leaf A fit b⟩,
    ?_, fee, hit⟩
  intro i
  have same : (C i).Matches (V.desk (C i).tag) :=
    ⟨(replies.2.2 i).sign, (replies.2.2 i).fresh⟩
  exact ⟨same, (C i).run_eq_on _ same⟩

#print axioms visibleProjection
#print axioms paidProjection
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
