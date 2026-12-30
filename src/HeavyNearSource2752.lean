import HeavyNearOrigin2752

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

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

theorem offset {f : FrameOf} {m : ℕ} {x y : Site} {z : ℤ}
    (hx : f.atSite m x (1024+z)) (hy : f.atSite m y z) :
    x = source y (f.turnBit false) := by
  apply Fin.ext
  cases h : f.reverse <;>
    simp [FrameOf.atSite,orient,Geometry.same,FrameOf.turnBit,h,source] at hx hy ⊢ <;> omega

theorem off_center (y : Site) (b : Bool) : source y b ≠ y := by
  intro h
  have e := congrArg Fin.val h
  cases b <;> simp [source] at e <;> omega

theorem opposite (y : Site) (b : Bool) : step (source y b) (!b) = step y b := by
  apply Fin.ext
  cases b <;> simp [source,step] <;> omega

theorem displaced (y : Site) (b : Bool) :
    Geometry.same (step (source y b) b).val ((step y b).val + 2*(b.toNat : ℤ)-1) := by
  cases b <;> simp [Geometry.same,step,source] <;> omega

theorem enters (x : Ticket) (t : ℕ)
    (hx : (Event.path k x).site t = source ((Event.path k r).site t) (Event.turn r t)) :
    x ∈ arrival k r t ↔ Event.turn x t = !(Event.turn r t) := by
  have ne : (Event.path k x).site t ≠ (Event.path k r).site t := by rw [hx]; exact off_center _ _
  constructor
  · intro h
    have hs := (mem_filter.mp h).2.2
    rw [Path.follows,Path.follows] at hs
    exact (requiredSource ne hs).2
  intro h
  refine mem_filter.mpr ⟨mem_univ _,ne,?_⟩
  rw [Path.follows,Path.follows,hx]
  change step _ (Event.turn x t) = step _ (Event.turn r t)
  rw [h,opposite]
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.offset
#print axioms MarkerTerms.NearArc.off_center
#print axioms MarkerTerms.NearArc.opposite
#print axioms MarkerTerms.NearArc.displaced
#print axioms MarkerTerms.NearArc.enters
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
