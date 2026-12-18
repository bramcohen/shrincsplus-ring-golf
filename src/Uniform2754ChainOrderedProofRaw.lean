import Uniform2754ChainOrderedProofDue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem newMarker (a : Fin n) (X : Bucket n) (hx : v.H a (X a))
    (i l : ℕ) (u : ℤ) (time : j < i) (lo : 32 ≤ j)
    (touch : (siblingFrame (Event.path k x) i).marker (Event.tapes k X) (i+1) l u a) :
    bill v a (i+1+l) ≤ v.base a/2048 := by
  by_cases m : a ∈ v.R
  · exact markedLater v a m X hx i l u time touch
  rcases mem_union.mp (v.all a) with z|z
  · have e := (mem_union.mp z).resolve_left m
    have nc := disjoint_right.mp v.separate z
    simp [bill,begins,m,e,Population.base,datedRate,nc,show 11-(i+1+l)=0 by omega]
  have nu : a ∉ v.U := fun hu => disjoint_left.mp v.separate z (mem_union_right _ hu)
  have site : (releaseFrame (Event.path k x) i (j+1)).atSite 0
      ((Event.tapes k X).pos a (j+1)) 0 := by
    change (releaseFrame (Event.path k x) i (j+1)).atSite 0 ((Event.path k (X a)).site (j+1)) 0
    rw [v.center a z _ hx]
    simp [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size]
  obtain ⟨b,q,t,w⟩ := physicalRelease (by omega) site touch
  have age : 10 ≤ i+1-(j+1)+l := by
    by_contra! e
    have bad := (releaseAge (by decide) (by decide) (by omega) q t w).2.2 (by decide)
    omega
  simp only [bill,begins,if_neg m,if_neg nu,Population.base,datedRate,if_pos z]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have s : 11-(i+1+l-(j+1)) ≤ 1 := by omega
  exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) s).trans_eq (pow_one _)
#print axioms newMarker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
