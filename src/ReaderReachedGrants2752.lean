import ReaderReachedTickets2752
import Uniform2752NonceGrantHide

/-! The reached ticket set controls both visible and hidden grants.
See ReaderReachedTickets2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService.VisibleDesk
open Uniform2754.Menu.Transport.QueueSite.Layout

open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 images2752)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope (bank)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem seeded_shared_reached_grants
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (x y : SeededMember a Q input × Tp (Q - 6)) (i j : ℕ)
    (k : P → Fin 3) (A : ℕ → ℕ) :
    letI := seededMemberTab a Q input
    let W := sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    let c := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks x)
    let e := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks y)
    c.entries (c.path i).1.2 = e.entries (e.path j).1.2 →
      available point2752 (ordinaryHash x.1) k A (c.path i).1.2 =
        available point2752 (ordinaryHash y.1) k A (e.path j).1.2 ∧
      grantHide k A (ordinaryHash x.1) (c.path i).1.2 =
        grantHide k A (ordinaryHash y.1) (e.path j).1.2 := by
  intro inst W c e same
  letI := seededMemberTab a Q input
  have sets := seeded_shared_reached_tickets a Q input b₀ desks d f menu x y i j same
  change tickets point2752 (ordinaryHash x.1) (c.path i).1.2 =
    tickets point2752 (ordinaryHash y.1) (e.path j).1.2 at sets
  constructor
  · funext l
    unfold available
    rw [sets]
  · funext slot
    unfold grantHide
    rw [sets]

theorem seeded_shared_fresh_grants
    (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (x y : SeededMember a Q input × Tp (Q - 6)) (es fs : Uniform2754.Compiler.History images2752.sizes) (q : Query)
    (k : P → Fin 3) (A : ℕ → ℕ) :
    letI := seededMemberTab a Q input
    let W := sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    let c := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks x)
    let e := paidCopy W (bank a Q) Q (seededCopies a Q input b₀ desks y)
    c.Fresh es q → e.Fresh fs q → c.entries es = e.entries fs →
      available point2752 (ordinaryHash x.1) k A es =
        available point2752 (ordinaryHash y.1) k A fs ∧
      grantHide k A (ordinaryHash x.1) es =
        grantHide k A (ordinaryHash y.1) fs := by
  intro inst W c e cx ey same
  letI := seededMemberTab a Q input
  obtain ⟨_,i,_,_,_,hi⟩ := cx
  obtain ⟨_,j,_,_,_,hj⟩ := ey
  have left : (c.path i).1.2 = es := by rw [hi]
  have right : (e.path j).1.2 = fs := by rw [hj]
  rw [← left, ← right] at same ⊢
  exact seeded_shared_reached_grants a Q input b₀ desks d f menu x y i j k A same

#print axioms seeded_shared_reached_grants
#print axioms seeded_shared_fresh_grants
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
