import Uniform2752NonceTagSource
import Uniform2752CertificateReader

/-! InstalledTagProjection2752. -/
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
variable (tags : B → TagRecord D) (desks : B → ReaderService.Desk images2752.sizes) (pre : I → Tp (min 4 (Q - 2)))
    (need : I → Prop)
    (r : B × ReaderLeaf.DeskKey → Fin 14) (cost : I → ℚ)

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
  (VisibleRequirements installed_source_and_projection)

def TagProjectionResult : Prop :=
    ∃ (s : VisibleSource B) (V : TagLeafProjection B), s.leaf = tagLeaf tags desks ∧ s.row = r ∧
      (∃ i, eligible F T a D R (xs i).member.val) ∧
      VisibleOpening d hb Q xs s.leaf ∧
        (∀ b, V.carry b = (s.leaf b).carry ∧ V.coins b = (s.leaf b).coins ∧
      V.pk b = (s.leaf b).pk ∧ (V.desk b).back = (s.leaf b).desk.back ∧
      (V.desk b).selector = (s.leaf b).desk.selector ∧
      (∀ es m o, (V.desk b).payload es m o = (s.leaf b).desk.payload es m o) ∧
      (∀ es q, (V.desk b).partialWord es q = (s.leaf b).desk.partialWord es q)) ∧
      (∀ k, ReaderLeaf.Visible.feasible s.row s.required k (actualBids V k) ∧
        ReaderLeaf.Visible.balanced s.row k (actualBids V k) ∧
        ReaderLeaf.Visible.markedAt s.required k (actualBids V k)) ∧
        (∀ b, Priced (V.desk b).quote) ∧
        ∀ i, let c := paidCopy d hb Q (xs i)
             let p := V.desk c.tag
             let s := (V.leaf c.tag).paidTag programs a (Q-2)
             let u := paidAtom Q xs pre i
             let g := (xs i).game
             c.Matches p ∧
              (∀ j ≤ Q - 6, Run (c.target p) c.tree Desk.labels j = c.path j) ∧
              cost i ≤ s.rateSum g u ∧ (need i → s.marked g u) ∧
              castQ (4*floorQ + (cost i + ind (need i))) ≤ castQ (4*floorQ) + s.bill g u

def TagProjectionTask : Prop :=
  Nonempty I →
  (∀ i, (paidCopy d hb Q (xs i)).Matches (tagLeaf tags desks (xs i).tag).desk) →
  ReaderLeaf.rowTest programs a (Q-2) (tagLeaf tags desks)
    (fun i => (xs i).tag) (fun i => (xs i).game) (paidAtom Q xs pre) need r cost →
  TagProjectionResult d hb Q xs tags desks pre need r cost

theorem installed_tag_projection (aligned : MemberAlignment Q xs tags) (obs : ObservedRow d Q xs)
    (active : Nonempty I)
    (agree : ∀ i, (paidCopy d hb Q (xs i)).Matches (tagLeaf tags desks (xs i).tag).desk)
    (ok : ReaderLeaf.rowTest programs a (Q-2) (tagLeaf tags desks) (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost) :
    TagProjectionResult d hb Q xs tags desks pre need r cost := by
  obtain ⟨s, hs, hr, hi, ho, hp, hf, hbids, hm, consume⟩ :=
    installed_tag_source d hb Q xs tags desks pre need r cost aligned obs active agree ok
  let v : VisibleRequirements (VisibleSource B) B :=
    interpret d hb Q xs (VisibleRequirements.mk (Source := VisibleSource B) (B := B))
  obtain ⟨V, openingV, spec⟩ :=
    installed_source_and_projection v s ho hp hf hbids hm
  have fields : ∀ b, V.carry b = (s.leaf b).carry ∧ V.coins b = (s.leaf b).coins ∧
      V.pk b = (s.leaf b).pk ∧ (V.desk b).back = (s.leaf b).desk.back ∧
      (V.desk b).selector = (s.leaf b).desk.selector ∧
      (∀ es m o, (V.desk b).payload es m o = (s.leaf b).desk.payload es m o) ∧
      (∀ es q, (V.desk b).partialWord es q = (s.leaf b).desk.partialWord es q) := by
    intro b
    obtain ⟨hc, hcoins, hpk, hback, hsel, hpay, hw, _, _⟩ := spec b
    exact ⟨hc, hcoins, hpk, hback, hsel, hpay, hw⟩
  have bids : ∀ k, ReaderLeaf.Visible.feasible s.row s.required k (actualBids V k) ∧
      ReaderLeaf.Visible.balanced s.row k (actualBids V k) ∧
      ReaderLeaf.Visible.markedAt s.required k (actualBids V k) := by
    rintro ⟨b, es, q⟩
    exact (spec b).2.2.2.2.2.2.2.2 es q
  exact ⟨s, V, hs, hr, hi, openingV, fields, bids, consume V fields (fun k => (bids k).1)⟩

#print axioms TagProjectionResult
#print axioms installed_tag_projection
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
