import Uniform2752NonceVisibleDirect
import Uniform2752NonceDirectCache

/-! NonceVisibleDesk2752. -/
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
    (fib : B → FibTab) (bids : B → List (Entry size) → Query → Bid)

def PaidPaths : Prop :=
  let C := fun i => paidCopy d hb Q (xs i)
  (∃ i, eligible F T a D R (xs i).member.val) ∧
    ∃ p : B → Desk size, (∀ b, (p b).selector = fib b) ∧ (∀ b, (p b).bid = bids b) ∧
      ∀ i, (C i).Matches (p (C i).tag) ∧
        ∀ j ≤ Q - 6, Run ((C i).target (p (C i).tag)) (C i).tree Desk.labels j = (C i).path j

theorem paidPaths_iff :
    PaidPaths d hb Q xs fib bids ↔
      Nonempty I ∧ Tests (fun i => paidCopy d hb Q (xs i)) fib := by
  let C := fun i => paidCopy d hb Q (xs i)
  constructor
  · rintro ⟨⟨i,_⟩,p,sel,bid,ok⟩
    exact ⟨⟨i⟩, necessary C fib bids ⟨p,sel,bid,fun j => (ok j).1⟩⟩
  · rintro ⟨⟨i⟩,tests⟩
    obtain ⟨p,sel,bid,ok⟩ := sufficient C fib bids tests
    exact ⟨⟨i,(xs i).member.property⟩,p,sel,bid,
      fun j => ⟨ok j,(C j).run_eq_on _ (ok j)⟩⟩

#print axioms paidPaths_iff
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
