import Uniform2754IncompletePrefixSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem

structure Layout (q : ℕ) where
  first : FrameOf
  frame : FrameOf
  start : ℤ
  left : OrbitLimits.Demand q
  right : OrbitLimits.Demand q

namespace Layout
variable {z : Bucket q × Ticket} {w : FrameOf} {d : Layout q}

def marks (d : Layout q) := d.left ++ d.right

structure Fits (d : Layout q) (j : Fin 44) (k : Fin 3) (L : ℕ) (w : FrameOf)
    (z : Bucket q × Ticket) : Prop where
  first : firstFrame k z.2 j.val = d.first
  frame : d.frame = w
  split : Split d.first (Event.tapes k z.1) (j.val+1) d.start L d.left d.right
  reverse : d.frame.reverse = d.first.reverse
  site : d.first.atSite 11 d.frame.site d.start

theorem existsFit (e : runAt j k L w z) : ∃ d : Layout q, d.Fits j k L w z := by
  obtain ⟨_,y,xs,ys,sp,_,rev,atY,_⟩ := e
  exact ⟨⟨_,w,y,xs,ys⟩,rfl,rfl,sp,rev,atY⟩

theorem Fits.allowed (ok : d.Fits j k L w z) (m : Mark (Fin q)) (hm : m ∈ d.marks) :
    (Cover.profile d.first (Event.tapes k z.1) (j.val+1) 11).allowed m := by
  rcases List.mem_append.mp hm with left|right
  · exact (Cover.Band.sided ok.split.before m left).1
  exact (Cover.Band.sided ok.split.after m right).1

theorem Fits.observed (ok : d.Fits j k L w z) :
    Uniform2754.HighSource.shape k (Event.path k z.2) j.val d.marks z.1 := by
  intro m hm
  unfold matchesAt
  change (firstFrame k z.2 j.val).atSite _ _ _
  rw [ok.first]
  exact (ok.allowed m hm).2.2.2

#print axioms existsFit
#print axioms Fits.observed
end Layout
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
