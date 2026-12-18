import Uniform2754ChainOrderedProofArrival
import Uniform2754ChainOrderedProofRaw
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

theorem sourceFresh (a : Fin n) (X : Bucket n) (hx : v.H a (X a))
    (t : ℕ) (b : Bool) (time : j < t) (lo : 32 ≤ j)
    (p : (Event.path k (X a)).site t=Reentry.source ((Event.path k x).site t) b) :
    bill v a t ≤ v.base a/2048 := by
  by_cases m : a ∈ v.R
  · exact markedSource v a m X hx t b time p
  rcases mem_union.mp (v.all a) with z|z
  · have e := (mem_union.mp z).resolve_left m
    have nc := disjoint_right.mp v.separate z
    simp [bill,begins,m,e,Population.base,datedRate,nc,show 11-t=0 by omega]
  have nu : a ∉ v.U := fun hu => disjoint_left.mp v.separate z (mem_union_right _ hu)
  have init : Geometry.same 0
      (((Event.path k (X a)).site (j+1)).val-((Event.path k x).site (j+1)).val : ℤ) := by
    rw [v.center a z _ hx,sub_self]
    rfl
  have age := (arrived X a b p (by omega) init (by decide) (by decide)).2.2 (by decide)
  simp only [bill,begins,if_neg m,if_neg nu,Population.base,datedRate,if_pos z]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have s : 11-(t-(j+1)) ≤ 1 := by omega
  exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) s).trans_eq (pow_one _)

theorem sourceCone {a w : Path} {t g : ℕ} {f : FrameOf} (base : f.atSite 0 (w.site t) 1)
    (b : Bool) (e : a.site (t+g)=Reentry.source (w.site (t+g)) b) :
    ∃ y : ℕ, 2^g ≤ y ∧ y ≤ 2^(g+1) ∧ f.atSite g (a.site (t+g)) (↑(1024+y:ℕ)) := by
  obtain ⟨u,v,m,p⟩ := cone base g
  have q := sourceGap b e
  unfold FrameOf.atSite Geometry.orient Geometry.same at p ⊢
  unfold Geometry.same at q
  split at p
  · rcases q with r|r
    · exact ⟨u+1,by omega,by omega,by split <;> first | omega | contradiction⟩
    · exact ⟨u,v,by omega,by split <;> first | omega | contradiction⟩
  · rcases q with r|r
    · exact ⟨u,v,by omega,by split <;> first | omega | contradiction⟩
    · exact ⟨u+1,by omega,by omega,by split <;> first | omega | contradiction⟩
#print axioms sourceFresh
#print axioms sourceCone
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
