import Uniform2752NonceVisibleProjection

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

structure VisibleSource (B : Type) where
  leaf : B → ReaderLeaf
  row : B × ReaderLeaf.DeskKey → Fin 14
  required : ReaderLeaf.Target (B × ReaderLeaf.DeskKey)

variable (P : B → ReaderLeaf)

def Transported : Prop :=
  ∀ i, let x := xs i
       let t := x.member
       let r := directRows d hb t
       (P x.tag).coins = coinAt T a D R t.val ∧
        (P x.tag).pk = packetKey (ordinaryHash t) r.signing.pair ∧
        r.signing.game = x.game ∧ starts r.signing.salt = x.head.1

def VisibleOpening : Prop :=
  ∀ i, let x := xs i
       let t := x.member
       let r := directRows d hb t
       let c := paidCopy d hb Q x
       (P x.tag).coins = coinAt T a D R t.val ∧
        (P x.tag).pk = packetKey (ordinaryHash t) r.signing.pair ∧
        c.tree = (P x.tag).physical.tree programs a (Q-2) ∧
        c.lookup = opening (config r.signing.game) (starts r.signing.salt) x.head.2

theorem visible_opening (tr : Transported d hb Q xs P) :
    VisibleOpening d hb Q xs P := by
  intro i x t r c
  obtain ⟨coins,key,game,st⟩ := tr i
  refine ⟨coins,key,?_,?_⟩
  · change treeAt a Q (coinAt T a D R t.val) (packetKey (ordinaryHash t) r.signing.pair) =
      treeAt a Q (P (xs i).tag).coins (P (xs i).tag).pk
    rw [coins,key]
  · change opening (config x.game) x.head.1 x.head.2 = _
    have gm : r.signing.game = x.game := game
    have hs : starts r.signing.salt = x.head.1 := st
    rw [gm,hs]

#print axioms visible_opening
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
