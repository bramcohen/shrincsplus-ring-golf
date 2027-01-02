import Uniform2752NonceVisibleSource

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

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ)
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2752 (images2752)
open ReaderService.MarkCapacity
variable (P : B → ReaderLeaf) (pre : I → Tp (min 4 (Q - 2)))
    (need : I → Prop)
    (r : B × ReaderLeaf.DeskKey → Fin 14) (cost : I → ℚ)


theorem installed_visible_source (tr : Transported d hb Q xs P)
    (active : Nonempty I)
    (agree : panelAgreement d hb Q xs fib P)
    (ok : ReaderLeaf.rowTest programs a (Q-2) P (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost) :
    ∃ s : VisibleSource B, s.leaf = P ∧ s.row = r ∧
      (∃ i, eligible F T a D R (xs i).member.val) ∧
      VisibleOpening d hb Q xs s.leaf ∧
      ((∀ b es m o, ∃ y, y = (s.leaf b).desk.payload es m o) ∧
       (∀ b es q, ∃ w, w = (s.leaf b).desk.partialWord es q)) ∧
      (∀ b es q, ∃ bid, ReaderLeaf.Visible.feasible s.row s.required (b,es,q) bid) ∧
      (∀ b es q bid, ReaderLeaf.Visible.feasible s.row s.required (b,es,q) bid →
         ReaderLeaf.Visible.balanced s.row (b,es,q) bid) ∧
      (∀ b es q bid, ReaderLeaf.Visible.feasible s.row s.required (b,es,q) bid →
         ReaderLeaf.Visible.markedAt s.required (b,es,q) bid) ∧
      ∀ V : TagLeafProjection B,
        (∀ b, V.carry b = (s.leaf b).carry ∧ V.coins b = (s.leaf b).coins ∧
      V.pk b = (s.leaf b).pk ∧ (V.desk b).back = (s.leaf b).desk.back ∧
      (V.desk b).selector = (s.leaf b).desk.selector ∧
      (∀ es m o, (V.desk b).payload es m o = (s.leaf b).desk.payload es m o) ∧
      (∀ es q, (V.desk b).partialWord es q = (s.leaf b).desk.partialWord es q)) →
        (∀ k, ReaderLeaf.Visible.feasible s.row s.required k (actualBids V k)) →
        (∀ b, Priced (V.desk b).quote) ∧
        ∀ i, let c := paidCopy d hb Q (xs i)
             let p := V.desk c.tag
             let s := (V.leaf c.tag).paidTag programs a (Q-2)
             let u := paidAtom Q xs pre i
             let g := (xs i).game
             c.Matches p ∧
              (∀ j ≤ Q - 6, Run (c.target p) c.tree Desk.labels j = c.path j) ∧
              cost i ≤ s.rateSum g u ∧ (need i → s.marked g u) ∧
              castQ (4*floorQ + (cost i + ind (need i))) ≤ castQ (4*floorQ) + s.bill g u := by
  obtain ⟨M,member,choose,localFacts,globalFacts⟩ :=
    visible_projection d hb Q xs fib P pre programs need r cost active agree ok
  refine ⟨⟨P,r,M⟩,rfl,rfl,member,visible_opening d hb Q xs P tr,
    ⟨fun _ _ _ _ => ⟨_,rfl⟩, fun _ _ _ => ⟨_,rfl⟩⟩,
    fun b es q => choose (b,es,q),
    fun b es q bid h => (localFacts (b,es,q) bid h).1,
    fun b es q bid h => (localFacts (b,es,q) bid h).2,?_⟩
  intro V aligned valid
  rw [projection_eq P V aligned]
  exact globalFacts (actualBids V) valid

#print axioms installed_visible_source
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
