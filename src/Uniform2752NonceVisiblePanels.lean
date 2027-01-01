import Uniform2752NonceVisibleSupport
import Uniform2752NonceVisiblePrices
import Uniform2752ReaderInputs2752
import ReaderSourceObservation2752

/-! VisibleJointProjection2752. -/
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

open _root_.Uniform2752.Reader.SourceObservation (joinTape)
variable (P : B → ReaderLeaf)

def panelAgreement : Prop :=
  (∀ b, (P b).desk.selector = fib b) ∧
  ∀ i, (paidCopy d hb Q (xs i)).Matches (P (xs i).tag).desk

theorem panels_iff (base : B → ReaderLeaf) :
    Tests (fun i => paidCopy d hb Q (xs i)) fib ↔
      ∃ P : B → ReaderLeaf, panelAgreement d hb Q xs fib P ∧
        ∀ b, (P b).carry = (base b).carry ∧ (P b).coins = (base b).coins ∧
          (P b).pk = (base b).pk := by
  let C := fun i => paidCopy d hb Q (xs i)
  constructor
  · intro tests
    obtain ⟨p,sel,_,hit⟩ := sufficient C fib (fun _ _ _ => silentBid 0) tests
    exact ⟨fun b => {(base b) with desk := p b},⟨sel,hit⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨p,⟨sel,hit⟩,_⟩
    exact necessary C fib (fun b => (p b).desk.bid)
      ⟨fun b => (p b).desk,sel,fun _ => rfl,hit⟩

def projected (A : B × ReaderLeaf.DeskKey → Bid) : TagLeafProjection B where
  carry b := (P b).carry
  coins b := (P b).coins
  pk b := (P b).pk
  desk b := (ReaderLeaf.bidding P A b).desk

theorem projected_paths (agree : panelAgreement d hb Q xs fib P)
    (A : B × ReaderLeaf.DeskKey → Bid) (i : I) :
    let c := paidCopy d hb Q (xs i)
    let p := (projected P A).desk c.tag
    c.Matches p ∧ ∀ j ≤ Q - 6, Run (c.target p) c.tree Desk.labels j = c.path j := by
  intro c p
  have same : c.Matches p := ⟨(agree.2 i).sign,(agree.2 i).fresh⟩
  exact ⟨same,c.run_eq_on p same⟩

def paidAtom (pre : I → Tp (min 4 (Q - 2))) (i : I) : ReaderAtom (Q-2) :=
  ((xs i).head.1,(xs i).head.2,joinTape Q (pre i) (xs i).suffix)

#print axioms panels_iff
#print axioms projected_paths
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
