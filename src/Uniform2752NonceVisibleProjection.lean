import Uniform2752NonceVisiblePanels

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

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ)
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2752 (images2752)
open ReaderService.MarkCapacity
variable (P : B → ReaderLeaf) (pre : I → Tp (min 4 (Q - 2)))
    (pg : Programs images2752.sizes) (need : I → Prop)
    (r : B × ReaderLeaf.DeskKey → Fin 14) (cost : I → ℚ)


theorem visible_projection (active : Nonempty I)
    (agree : panelAgreement d hb Q xs fib P)
    (ok : ReaderLeaf.rowTest pg a (Q-2) P (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost) :
    ∃ M : ReaderLeaf.Target (B × ReaderLeaf.DeskKey),
      (∃ i, eligible F T a D R (xs i).member.val) ∧
      (∀ k, ∃ b, ReaderLeaf.Visible.feasible r M k b) ∧
      (∀ k b, ReaderLeaf.Visible.feasible r M k b →
        ReaderLeaf.Visible.balanced r k b ∧ ReaderLeaf.Visible.markedAt M k b) ∧
      ∀ A : B × ReaderLeaf.DeskKey → Bid,
        (∀ k, ReaderLeaf.Visible.feasible r M k (A k)) →
        let V := projected P A
        (∀ b, Priced (V.desk b).quote) ∧
        ∀ i, let c := paidCopy d hb Q (xs i)
             let p := V.desk c.tag
             let s := (V.leaf c.tag).paidTag pg a (Q-2)
             let u := paidAtom Q xs pre i
             let g := (xs i).game
             c.Matches p ∧
              (∀ j ≤ Q - 6, Run (c.target p) c.tree Desk.labels j = c.path j) ∧
              cost i ≤ s.rateSum g u ∧ (need i → s.marked g u) ∧
              castQ (4*floorQ + (cost i + ind (need i))) ≤ castQ (4*floorQ) + s.bill g u := by
  obtain ⟨M,fit,cov⟩ := (allocation_iff r _).mp ok.2.2
  obtain ⟨i₀⟩ := active
  refine ⟨M,⟨i₀,(xs i₀).member.property⟩,ReaderLeaf.Visible.local_choice r M fit,ReaderLeaf.Visible.local_fields r M,?_⟩
  intro A valid V
  obtain ⟨priced,fee,hit⟩ := ReaderLeaf.Visible.all_choices pg a (Q-2) P (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost M A ok.2.1 cov valid
  refine ⟨ReaderLeaf.bid_priced P A priced,?_⟩
  intro i c p s u g
  have paths := projected_paths d hb Q xs fib P agree A i
  exact ⟨paths.1,paths.2,fee i,hit i,s.charge_bill g u (hit i) (fee i)⟩

#print axioms visible_projection
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
