import Uniform2752NonceDeskBackground
import Uniform2752NonceDirectCache

/-! NonceDeskBackground2752. -/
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

open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq)
open _root_.Alias29.Contest (extend)
variable {I : Type} (xs : I → PaidCopy (Member F T a D R) B (Q - 6))
    (fib : B → FibTab) (bids : B → List (Entry size) → Query → Bid)

def PadCoordinate : Prop :=
  ∀ i j, (xs i).tag = (xs j).tag → ∀ hp : padding ∈ D,
    MemberTab.tab (xs i).member ⟨padding,hp⟩ = MemberTab.tab (xs j).member ⟨padding,hp⟩

def FrameCoordinate : Prop :=
  ∀ i l, fib (xs i).tag (l,(xs i).head.2 l) =
    ordinaryHash (xs i).member (msg l.1 l.2)

theorem padCoordinate_out (out : padding ∉ D) : PadCoordinate Q xs := by
  intro _ _ _ hp
  exact (out hp).elim

theorem paidPads (same : PadCoordinate Q xs) (b : B) :
    UniqueAt (PadAt (fun i => paidCopy d hb Q (xs i)) b) := by
  rintro y z ⟨i,es,_,hi,rfl⟩ ⟨j,fs,_,hj,rfl⟩
  have eq : (xs i).tag = (xs j).tag := hi.trans hj.symm
  rw [ordinaryLow _ _ _ _ _ _ (.inl padQ_low),ordinaryLow _ _ _ _ _ _ (.inl padQ_low)]
  by_cases hp : padding ∈ D
  · simp only [ordinaryHash,extend,dif_pos hp]
    exact same i j eq hp
  · simp only [ordinaryHash,extend,dif_neg hp]

theorem paidPaths_of_coordinates (live : Nonempty I)
    (same : PadCoordinate Q xs) (frames : FrameCoordinate Q xs fib)
    (signs : ∀ b E m l, UniqueAt (SignAt (fun i => paidCopy d hb Q (xs i)) b E m l))
    (words : ∀ b E q, Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q)) :
    PaidPaths d hb Q xs fib bids := by
  refine (paidPaths_iff d hb Q xs fib bids).mpr
    ⟨live,signs,words,paidPads d hb Q xs same,?_⟩
  intro i es q l _ fr
  obtain ⟨r,m⟩ := l
  have eq := frame_eq.mp fr
  subst q
  rw [ordinaryLow _ _ _ _ _ _ (.inr (msg_low m r))]
  exact frames i (r,m)

#print axioms padCoordinate_out
#print axioms paidPads
#print axioms paidPaths_of_coordinates
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
