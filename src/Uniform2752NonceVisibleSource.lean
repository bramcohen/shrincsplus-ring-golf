import Uniform2752NonceVisibleOpening

/-! VisibleInstalledSource2752. -/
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

/-- Instantiate with VisibleRequirements.mk at Source = VisibleSource B. -/
def interpret {V : Type}
    (mk :
      (VisibleSource B → B → Carry point2752) →
      (VisibleSource B → B → Coins) →
      (VisibleSource B → B → PublicKey) →
      (VisibleSource B → B → BitVec 256) →
      (VisibleSource B → B → FibTab) →
      (VisibleSource B → Prop) →
      (VisibleSource B → B → List (ReaderService.Entry images2752.sizes) → Message →
        ReaderService.Lookup → Option (Signature images2752.sizes) → Prop) →
      (VisibleSource B → B → List (ReaderService.Entry images2752.sizes) → Query →
        Option (BitVec 256) → Prop) →
      (VisibleSource B → B → List (ReaderService.Entry images2752.sizes) → Query → Bid → Prop) →
      (VisibleSource B → B → List (ReaderService.Entry images2752.sizes) → Query → Bid → Prop) →
      (VisibleSource B → B → List (ReaderService.Entry images2752.sizes) → Query → Bid → Prop) →
      V) : V :=
  mk (fun s b => (s.leaf b).carry) (fun s b => (s.leaf b).coins)
    (fun s b => (s.leaf b).pk) (fun s b => (s.leaf b).desk.back)
    (fun s b => (s.leaf b).desk.selector)
    (fun s => VisibleOpening d hb Q xs s.leaf)
    (fun s b es m o y => y = (s.leaf b).desk.payload es m o)
    (fun s b es q w => w = (s.leaf b).desk.partialWord es q)
    (fun s b es q => ReaderLeaf.Visible.feasible s.row s.required (b,es,q))
    (fun s b es q => ReaderLeaf.Visible.balanced s.row (b,es,q))
    (fun s b es q => ReaderLeaf.Visible.markedAt s.required (b,es,q))

def actualBids (V : TagLeafProjection B) (k : B × ReaderLeaf.DeskKey) : Bid :=
  (V.desk k.1).bid k.2.1 k.2.2

theorem projection_eq (P : B → ReaderLeaf) (V : TagLeafProjection B)
    (fields : ∀ b, V.carry b = (P b).carry ∧ V.coins b = (P b).coins ∧
      V.pk b = (P b).pk ∧ (V.desk b).back = (P b).desk.back ∧
      (V.desk b).selector = (P b).desk.selector ∧
      (∀ es m o, (V.desk b).payload es m o = (P b).desk.payload es m o) ∧
      (∀ es q, (V.desk b).partialWord es q = (P b).desk.partialWord es q)) :
    V = projected P (actualBids V) := by
  have carry : V.carry = (fun b => (P b).carry) := funext fun b => (fields b).1
  have coins : V.coins = (fun b => (P b).coins) := funext fun b => (fields b).2.1
  have key : V.pk = (fun b => (P b).pk) := funext fun b => (fields b).2.2.1
  have desk : V.desk = (projected P (actualBids V)).desk := by
    funext b
    obtain ⟨_,_,_,back,sel,pay,word⟩ := fields b
    have eqp : (V.desk b).payload = (P b).desk.payload := funext fun es => funext fun m => funext (pay es m)
    have eqw : (V.desk b).partialWord = (P b).desk.partialWord := funext fun es => funext (word es)
    change V.desk b = ⟨(P b).desk.back,(P b).desk.selector,(P b).desk.payload,
      (P b).desk.partialWord,(V.desk b).bid⟩
    rw [← back,← sel,← eqp,← eqw]
  have ext : ∀ U W : TagLeafProjection B, U.carry = W.carry →
      U.coins = W.coins → U.pk = W.pk → U.desk = W.desk → U = W := by
    rintro ⟨u,v,w,x⟩ ⟨y,z,j,k⟩
    change u = y → v = z → w = j → x = k → _
    rintro rfl rfl rfl rfl
    rfl
  exact ext _ _ carry coins key desk

#print axioms interpret

#print axioms projection_eq
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
