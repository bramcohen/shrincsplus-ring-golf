import HeavySiteVisits2752
import HeavySiteOrder2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.Sieve.Later Contacts.Sieve.Columns.Fanout Uniform2752InteriorBandTariff
variable {q : ℕ} (B : Book X) (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Turn)

theorem unique_site {f : FrameOf} {i : ℕ} {x y : Contacts.Site} {z : ℤ}
    (h : f.atSite i x z) (g : f.atSite i y z) : x = y := by
  apply Fin.ext
  cases e : f.reverse <;>
    simp [FrameOf.atSite,Geometry.orient,Geometry.same,e] at h g <;> omega

def RepresentsAt (f : FrameOf) (x : X) (i : ℕ) (z : ℤ) :=
  (B.layout.atSite x).role.date = t.val+2+i ∧
    f.atSite i (B.layout.atSite x).point (1024+z)

theorem marker_seen {f : FrameOf} {x : X} {i : ℕ} {z : ℤ}
    (rep : B.RepresentsAt t f x i z)
    (pass : ∃ l, f.marker (Event.tapes k a) (t.val+2) i z l) : B.seen k a t x := by
  obtain ⟨l,_,_,pos⟩ := pass
  unfold seen
  rw [rep.1]
  exact ⟨l,unique_site pos rep.2⟩

structure GridSites (frame : FrameOf) (key : X → Key) (S : Finset X) : Prop where
  valid : ∀ x ∈ S, Grid.valid (key x)
  inj : Set.InjOn key S
  role : ∀ x ∈ S, ∃ i, (B.layout.atSite x).role = .marker t i
  positions : ∀ x ∈ S, B.RepresentsAt t frame x (key x).1.val (key x).2.val
  cover : ∀ y, Grid.valid y → ¬ Grid.removed t.val y → ∃ x ∈ S, key x = y

theorem occupied {frame : FrameOf} {key : X → Key} {S : Finset X}
    (grid : B.GridSites t frame key S) :
    Grid.occupied frame (Event.tapes k a) t.val ⊆ (S.filter (B.seen k a t)).image key := by
  intro y hy
  obtain ⟨⟨valid,pass⟩,keep⟩ := (mem_filter.mp hy).2
  obtain ⟨x,hx,rfl⟩ := grid.cover y valid keep
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,B.marker_seen k a t (grid.positions x hx) pass⟩,rfl⟩
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.unique_site
#print axioms MarkerTerms.Menus.Book.marker_seen
#print axioms MarkerTerms.Menus.Book.occupied
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
